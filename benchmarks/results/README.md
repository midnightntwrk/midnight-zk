# Recorded results

A run of the standard workloads for each release, kept in the repository so
that the speed of the prover can be followed from one version to the next.

An entry is the pair of files that `run` writes, named after the versions of
`midnight-proofs` and `midnight-circuits` it measured:

- `<machine>/proofs-<version>-circuits-<version>.json` has every sample and
  is the input of `compare`;
- `<machine>/proofs-<version>-circuits-<version>.md` has the same run as
  tables.

Times measured on different machines are not comparable, so each machine has
its own directory.

## Entries

| machine         | proofs     | circuits   | date       | results                                                                                                                                             |
| --------------- | ---------- | ---------- | ---------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| `ryzen-9-9950x` | 0.8.3      | 7.3.0      | 2026-11-30 | [tables](ryzen-9-9950x/proofs-0.8.3-circuits-7.3.0.md), [samples](ryzen-9-9950x/proofs-0.8.3-circuits-7.3.0.json)                                   |
| `ryzen-9-9950x` | 0.9.0-rc.2 | 8.0.0-rc.2 | 2026-11-27 | [tables](ryzen-9-9950x/proofs-0.9.0-rc.2-circuits-8.0.0-rc.2.md), [samples](ryzen-9-9950x/proofs-0.9.0-rc.2-circuits-8.0.0-rc.2.json)               |

`ryzen-9-9950x` is an AMD Ryzen 9 9950X with 32 logical cores, on Linux.

- **0.8.3 / 7.3.0** are the versions on crates.io, with `midnight-zk-stdlib`
  2.4.0 and `midnight-aggregation` 0.1.0. They predate this crate, so they
  were measured with a port of it that builds against the published crates:
  the branch `nev/benchmarks-published`, commit `2fb4db55797a`. The published
  crates have KZG only and the previous range-check chip, with the number of
  range-check columns of their own examples. `aggregation` verifies KZG proofs
  in-circuit there, and it and `ivc_step` need k = 19.
- **0.9.0-rc.2 / 8.0.0-rc.2** is the tag `midnight-zk-stdlib-v3.0.0-rc.2`,
  commit `4575056a`, measured with this crate added on top of it. Its files
  name that local commit, `1a68fcb73f4c`.

## History

Median proving time under KZG at 32 threads on `ryzen-9-9950x`, with k in
parentheses.

| workload       |  0.8.3 / 7.3.0 |    0.9.0-rc.2 / 8.0.0-rc.2 |
| -------------- | -------------: | -------------------------: |
| `zswap_output` | 245.87 ms (13) |              98.30 ms (13) |
| `poseidon`     | 269.52 ms (14) |             152.69 ms (14) |
| `sha_preimage` | 156.10 ms (13) |              65.93 ms (13) |
| `ecdsa`        |   1.787 s (15) |             649.18 ms (15) |
| `schnorr`      | 101.17 ms (11) |              24.32 ms (10) |
| `jwt`          |   5.068 s (17) |               1.802 s (17) |
| `aggregation`  |  21.669 s (19) |               1.052 s (16) |
| `ivc_step`     |  20.892 s (19) | 839.29 ms (15), fflonk-t8  |

From 0.9.0 on, `ivc_step` runs under fflonk-t8, the scheme of the IVC, and
`aggregation` verifies fflonk proofs in-circuit.

## Adding an entry

For a release, on an otherwise idle machine, from a checkout of its tag with
no uncommitted changes:

```sh
out=benchmarks/results/<machine>/proofs-<version>-circuits-<version>
cargo run -p midnight-benchmarks --release -- run \
  --pcs kzg,fflonk-t8 --threads max --samples 5 \
  --json "$out.json" --markdown "$out.md"
```

This is the selection of
[Measuring a change for a pull request](../README.md#measuring-a-change-for-a-pull-request)
and takes a few minutes. Then add a row to the table of entries and a column
to the history.

## Comparing two entries

```sh
cargo run -p midnight-benchmarks --release -- compare \
  benchmarks/results/<machine>/<older>.json \
  benchmarks/results/<machine>/<newer>.json
```

Two entries are runs taken weeks or months apart, and two runs of the same
build can already differ by a few percent. The comparison shows the trend
across many changes; the effect of a single change is measured with
`scripts/ab.sh`, which runs both sides alternately.

`VK HASH MISMATCH` for a workload means that its circuit changed between the
two entries, so its times include the effect of that change on the circuit.
