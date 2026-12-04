use std::{
    collections::BTreeMap,
    iter::{self},
};

use ff::Field;
use midnight_curves::ff_ext::WithExtension;

use super::{Error, VerifyingKey};
use crate::{
    plonk::{ProofField, argument, evaluate_identities, traces::VerifierTrace},
    poly::{PolynomialLabel, Rotation, VerifierQuery, commitment::PolynomialCommitmentScheme},
    transcript::{Hashable, Transcript, TranscriptField},
};

/// Given a plonk proof, this function parses it to extract the verifying trace.
/// This function computes all Fiat-Shamir challenges, with the exception of
/// `x`, which is computed in [verify_algebraic_constraints]
pub fn parse_trace<F, PCS, T>(
    vk: &VerifyingKey<F, PCS>,
    // Unlike the prover, the verifier gets their instances in two arguments:
    // committed and normal (non-committed). Note that the total number of
    // instance columns is expected to be the sum of committed instances and
    // normal instances. (Committed instances go first, that is, the first
    // instance columns are devoted to committed instances.)
    #[cfg(feature = "committed-instances")] committed_instances: &[PCS::Commitment],
    instances: &[&[F]],
    transcript: &mut T,
) -> Result<VerifierTrace<F, PCS>, Error>
where
    F: TranscriptField<T::Hash> + WithExtension<Ext: TranscriptField<T::Hash>> + Ord,
    PCS: PolynomialCommitmentScheme<F>,
    PCS::Commitment: Hashable<T::Hash>,
    T: Transcript,
{
    #[cfg(not(feature = "committed-instances"))]
    let committed_instances: Vec<PCS::Commitment> = vec![];

    // Check that instances matches the expected number of instance columns
    if committed_instances.len() + instances.len() != vk.cs.num_instance_columns {
        return Err(Error::InvalidInstances);
    }

    // Hash verification key into transcript.
    let vk_absorbed = vk.absorb_into(transcript)?;
    let phase0_committed = argument::verifier::Committed::from_key(&vk_absorbed);

    for commitment in committed_instances.iter() {
        transcript.common(commitment)?
    }

    for instance in instances.iter() {
        transcript.common(&F::from_u128(instance.len() as u128))?;
        for value in instance.iter() {
            transcript.common(value)?;
        }
    }

    let phase1_committed = argument::verifier::Committed::read(&vk.phase1_labels(), transcript)?;

    // Sample theta challenge for keeping lookup columns linearly independent
    let theta: F::Ext = transcript.squeeze_challenge();

    // Sample beta challenge
    let beta: F::Ext = transcript.squeeze_challenge();

    // Sample gamma challenge
    let gamma: F::Ext = transcript.squeeze_challenge();

    // Sample the trash challenge after the advices have been committed to
    let trash_challenge: F::Ext = transcript.squeeze_challenge();

    let phase2_committed = argument::verifier::Committed::read(&vk.phase2_labels(), transcript)?;

    // Sample y challenge, which keeps the gates linearly independent.
    let y: F::Ext = transcript.squeeze_challenge();

    Ok(VerifierTrace {
        phase0_committed,
        phase1_committed,
        phase2_committed,
        beta,
        gamma,
        theta,
        trash_challenge,
        y,
    })
}

/// Given a VerifierTrace, this function computes the opening challenge, x,
/// and proceeds to verify the algebraic constraints with the claimed
/// evaluations. This function does not verify the PCS proof.
///
/// The verifier will error if there are trailing bits in the transcript.
pub fn verify_algebraic_constraints<F, PCS, T>(
    vk: &VerifyingKey<F, PCS>,
    trace: VerifierTrace<F, PCS>,
    // Unlike the prover, the verifier gets their instances in two arguments:
    // committed and normal (non-committed). Note that the total number of
    // instance columns is expected to be the sum of committed instances and
    // normal instances. (Committed instances go first, that is, the first
    // instance columns are devoted to committed instances.)
    #[cfg(feature = "committed-instances")] committed_instances: &[PCS::Commitment],
    instances: &[&[F]],
    transcript: &mut T,
) -> Result<PCS::VerificationGuard, Error>
where
    F: ProofField<T::Hash>,
    PCS: PolynomialCommitmentScheme<F>,
    PCS::Commitment: Hashable<T::Hash>,
    T: Transcript,
{
    #[cfg(not(feature = "committed-instances"))]
    let committed_instances: Vec<PCS::Commitment> = vec![];

    let nb_committed_instances = committed_instances.len();

    let VerifierTrace {
        phase0_committed,
        phase1_committed,
        phase2_committed,
        beta,
        gamma,
        theta,
        trash_challenge,
        y,
    } = trace;

    // Read the commitment to the quotient polynomial h(X) = nu(X)/(X^n-1) from
    // the transcript. The prover splits h(X) into `quotient_poly_degree + 1`
    // limbs, committed to as one group.
    let quotient_labels: Vec<_> = (0..vk.domain.get_quotient_poly_degree() + 1)
        .flat_map(|i| argument::coordinates::<F>(PolynomialLabel::QuotientPiece(i)))
        .collect();
    let quotient_committed = argument::verifier::Committed::read(&quotient_labels, transcript)?;

    // Sample x challenge, which is used to ensure the circuit is
    // satisfied with high probability.
    let x: F::Ext = PCS::squeeze_evaluation_point(transcript);

    let s = vk.cs.quotient_limb_blinders() as u64;
    let splitting_factor = x.pow_vartime([vk.n() - s]);
    let xn = splitting_factor * x.pow_vartime([s]);

    let instance_evals: Vec<F::Ext> = {
        let (min_rotation, max_rotation) =
            vk.cs.instance_queries.iter().fold((0, 0), |(min, max), (_, rotation)| {
                if rotation.0 < min {
                    (rotation.0, max)
                } else if rotation.0 > max {
                    (min, rotation.0)
                } else {
                    (min, max)
                }
            });
        let max_instance_len = instances
            .iter()
            .map(|instance| instance.len())
            .max_by(Ord::cmp)
            .unwrap_or_default();
        if max_instance_len > (vk.n() as usize).saturating_sub(vk.cs.blinding_factors() + 1) {
            return Err(Error::InstanceTooLarge);
        }
        let l_i_s = &vk.domain.l_i_range(
            x,
            xn,
            -max_rotation..max_instance_len as i32 + min_rotation.abs(),
        );
        vk.cs
            .instance_queries
            .iter()
            .map(|(column, rotation)| {
                if column.index() < nb_committed_instances {
                    transcript.read()
                } else {
                    let instance = instances[column.index() - nb_committed_instances];
                    let offset = (max_rotation - rotation.0) as usize;
                    let l_i_s = &l_i_s[offset..offset + instance.len()];
                    Ok(l_i_s.iter().zip(instance.iter()).map(|(l, v)| *l * v).sum())
                }
            })
            .collect::<Result<Vec<_>, _>>()?
    };

    let domain = vk.get_domain();
    let cs = vk.cs();

    let x_rotations: BTreeMap<Rotation, F::Ext> = argument::rotations(cs)
        .into_iter()
        .map(|rotation| (rotation, domain.rotate_omega(x, rotation)))
        .collect();

    let phase0_evaluated = phase0_committed.evaluate(cs, &x_rotations, transcript)?;

    let phase1_evaluated = phase1_committed.evaluate(cs, &x_rotations, transcript)?;
    let phase2_evaluated = phase2_committed.evaluate(cs, &x_rotations, transcript)?;
    let mut quotient_evaluated = quotient_committed.evaluate(cs, &x_rotations, transcript)?;

    let phase0_evals = &phase0_evaluated.evals_map;
    let phase1_evals = &phase1_evaluated.evals_map;
    let phase2_evals = &argument::combine_coordinates::<F>(&phase2_evaluated.evals_map);

    // Evaluate the batched identities, nu(x)
    let nu_eval = evaluate_identities(
        vk,
        &instance_evals,
        phase0_evals,
        phase1_evals,
        phase2_evals,
        x,
        xn,
        beta,
        gamma,
        theta,
        trash_challenge,
        y,
    );

    // h_0(x) is derived from nu(x) = (x^n - 1) h(x), for
    // h(x) = h_0(x) + x^{n-S} h_1(x) + ..., so that opening h_0 at it checks
    // the identities. The proof holds every coordinate of h_0(x) but the first,
    // which is derived from them, as the first element of the basis is 1.
    let quotient_evals = argument::combine_coordinates::<F>(&quotient_evaluated.evals_map);
    let higher_limbs = (quotient_evals.values().skip(1).rev()).fold(F::Ext::ZERO, |acc, evals| {
        (acc + evals[0].eval()) * splitting_factor
    });
    let vanishing_inv = Option::<F::Ext>::from((xn - F::Ext::ONE).invert())
        .ok_or(Error::ConstraintSystemFailure)?;
    let h0_labels = argument::coordinates::<F>(PolynomialLabel::QuotientPiece(0));
    let h0_eval = (h0_labels.iter().enumerate().skip(1)).fold(
        nu_eval * vanishing_inv - higher_limbs,
        |acc, (i, label)| {
            acc - argument::basis::<F>(i) * quotient_evaluated.evals_map[label][0].eval()
        },
    );
    quotient_evaluated.insert(h0_labels[0].clone(), x, h0_eval);

    // Collect queries that are checked in the multi-open argument
    //
    // The multi-open scales the first commitment by 1, which is best spent on
    // one read from the proof: the phase-0 commitments are known in advance and
    // a committed instance may be a constant, so both go after phases 1 and 2.
    let queries = iter::empty()
        .chain(phase1_evaluated.queries())
        .chain(phase2_evaluated.queries())
        .chain(phase0_evaluated.queries())
        .chain(vk.cs.instance_queries.iter().enumerate().filter_map(
            |(query_index, &(column, at))| {
                if column.index() < nb_committed_instances {
                    Some(VerifierQuery::new(
                        x_rotations[&at],
                        &committed_instances[column.index()],
                        PolynomialLabel::CommittedInstance(column.index()),
                        instance_evals[query_index],
                    ))
                } else {
                    None
                }
            },
        ))
        .chain(quotient_evaluated.queries())
        .collect::<Vec<_>>();

    // We are now convinced the circuit is satisfied so long as the
    // polynomial commitments open to the correct values, which is true as long
    // as the following accumulator passes the invariant.
    PCS::multi_prepare(vk.get_domain().k(), &queries, transcript).map_err(|_| Error::Opening)
}

/// Prepares a plonk proof into a PCS instance that can be finalized or
/// batched. It is responsibility of the verifier to check the validity of the
/// instance columns.
///
/// The verifier will error if there are trailing bytes in the transcript.
pub fn prepare<F, PCS, T>(
    vk: &VerifyingKey<F, PCS>,
    // Unlike the prover, the verifier gets their instances in two arguments:
    // committed and normal (non-committed). Note that the total number of
    // instance columns is expected to be the sum of committed instances and
    // normal instances. (Committed instances go first, that is, the first
    // instance columns are devoted to committed instances.)
    #[cfg(feature = "committed-instances")] committed_instances: &[PCS::Commitment],
    instances: &[&[F]],
    transcript: &mut T,
) -> Result<PCS::VerificationGuard, Error>
where
    F: ProofField<T::Hash>,
    PCS: PolynomialCommitmentScheme<F>,
    PCS::Commitment: Hashable<T::Hash>,
    T: Transcript,
{
    let trace = parse_trace(
        vk,
        #[cfg(feature = "committed-instances")]
        committed_instances,
        instances,
        transcript,
    )?;

    verify_algebraic_constraints(
        vk,
        trace,
        #[cfg(feature = "committed-instances")]
        committed_instances,
        instances,
        transcript,
    )
}
