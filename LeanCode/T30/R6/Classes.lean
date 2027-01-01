module
public import T30.Count15

/-!
# The classes of the search

`index A` is `n4 + 32 n7 + 1024 n8`, where `nk` is the number of vertices with `k` neighbours. At 30 points the
search is made for every class with at most two vertices of degree eight.
-/

@[expose] public section
namespace T30.Census
def live : List ℕ := census
theorem live_known : ∀ x ∈ live, x ∈ census := fun _ h => h
end T30.Census
