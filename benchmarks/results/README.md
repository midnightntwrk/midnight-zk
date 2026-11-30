# Recorded results

Runs of the standard selection on `main`, kept in the repository so that the
speed of the prover can be followed from one commit to another.

An entry is the pair of files that `run` writes, named after the date of the
run and the commit:

- `<machine>/<date>-<commit>.json` has every sample and is the input of
  `compare`;
- `<machine>/<date>-<commit>.md` has the same run as tables.

Times measured on different machines are not comparable, so each machine has
its own directory.

## Entries

| machine         | CPU                                 | date       | commit                     | results                                                                                           |
| --------------- | ----------------------------------- | ---------- | -------------------------- | ------------------------------------------------------------------------------------------------- |
| `ryzen-9-9950x` | AMD Ryzen 9 9950X, 32 logical cores | 2026-11-27 | `4575056a` with this crate | [tables](ryzen-9-9950x/2026-11-27-4575056a.md), [samples](ryzen-9-9950x/2026-11-27-4575056a.json) |

The first entry predates this crate on `main`. It was measured on `main` at
`4575056a` with the crate added on top, and its files name that local commit,
`1a68fcb73f4c`.

## Adding an entry

On an otherwise idle machine, from a checkout of the commit of `main` to
record, with no uncommitted changes:

```sh
out=benchmarks/results/<machine>/$(date -u +%F)-$(git rev-parse --short=8 HEAD)
cargo run -p midnight-benchmarks --release -- run \
  --pcs kzg,fflonk-t8 --threads max --samples 5 \
  --json "$out.json" --markdown "$out.md"
```

This is the selection of
[Measuring a change for a pull request](../README.md#measuring-a-change-for-a-pull-request)
and takes a few minutes. Then add a row to the table above. An entry is worth
adding when a change that affects the speed of the prover is merged, and at
each release.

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
