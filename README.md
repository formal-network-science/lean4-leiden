# Leiden (Traag, Waltman, van Eck 2019), in Lean

A Lean 4 formalization, in progress, of Traag, Waltman, van Eck (2019), "From Louvain to Leiden: guaranteeing well-connected communities", <https://doi.org/10.1038/s41598-019-41695-z>.

This paper belongs to the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
