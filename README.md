# rhone-theory

Population genetics in Lean 4.

These results were achieved through a combination of human expertise, our own internal tools, models, and algorithms, and third-party models from Google, OpenAI, Anthropic, and Meta.

| Path | Content |
|---|---|
| `Rhone/` | Lean library, one directory per area of mathematics |
| `Rhone/External/` | ports of formalizations developed elsewhere (see [NOTICE](NOTICE)) |
| `Palomar/` | registry entries: Challenge, Solution, comparator |
| `graph/bib/rhone.bib` | bibliography |

```
lake exe cache get
lake build
```

Lean and Mathlib `v4.35.0-rc3`.

Depends only on [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0).

Pull requests are not accepted. Report problems through the issue tracker; see
[SECURITY.md](SECURITY.md).

Apache-2.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
