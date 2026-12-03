use std::marker::PhantomData;

use ff::PrimeField;
use midnight_curves::ff_ext::ExtensionField;

use super::Argument;
use crate::{
    plonk::evaluation::evaluate,
    poly::{EvaluationDomain, LagrangeCoeff, Polynomial},
    utils::arithmetic::parallelize,
};

impl<F: PrimeField> Argument<F> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn compute_trash_poly<'a, E: ExtensionField<F>>(
        &self,
        domain: &EvaluationDomain<F>,
        trash_challenge: E,
        advice_values: &'a [Polynomial<F, LagrangeCoeff>],
        fixed_values: &'a [Polynomial<F, LagrangeCoeff>],
        instance_values: &'a [Polynomial<F, LagrangeCoeff>],
    ) -> Polynomial<E, LagrangeCoeff> {
        let n = domain.n as usize;
        let mut values = vec![E::ZERO; n];
        for expression in self.constraint_expressions.iter() {
            let evals = evaluate(
                expression,
                n,
                0,
                fixed_values,
                advice_values,
                instance_values,
            );
            parallelize(&mut values, |values, start| {
                for (value, eval) in values.iter_mut().zip(evals[start..].iter()) {
                    *value = *value * trash_challenge + E::from(*eval);
                }
            });
        }
        Polynomial {
            values,
            _marker: PhantomData,
        }
    }
}
