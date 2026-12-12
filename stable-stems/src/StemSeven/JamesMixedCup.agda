{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesMixedCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import StemSeven.JamesReading as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesFiniteNull as Fin
import StemSeven.JamesProduct as T
open import StemSeven.JamesDimension using (dim-stage₂; dim-sphere)

-- Use the normalized degree-eight sphere class along the *actual* first collapse.
linear : typ J.stage → coHomK 4
linear x = T.linear (T.as-words (fst Fin.include x))

mixed : typ J.stage → coHomK 12
mixed x = _⌣ₖ_ {n = 4} {m = 8} (linear x) Tr.∣ fst J.collapse x ∣ₕ

Trivialization = (x : typ J.stage) → mixed x ≡ 0ₖ 12
trivialization : PT.∥ Trivialization ∥₁
trivialization = PT.map (λ h x → cong mixed (sym (retEq e x)) ∙ h (fst e x))
  (dim-stage₂ (λ w → mixed (invEq e w) ≡ 0ₖ 12)
    (λ w → isConnectedSubtr 9 3 (isConnectedPath 12 (isConnectedKn 11) _ _)))
  where e = J.J₂.C≃J₂

K = Ω (coHomK-ptd 12)

-- The canonical contraction furnished by the fibre path ends at the same
-- zero as the chosen null of the mixed product on J₂. Their difference is a loop.
fibre-loop : Trivialization → typ J.Q.fib → typ K
fibre-loop h (x , p) = sym (h x)
  ∙∙ cong (λ v → _⌣ₖ_ {n = 4} {m = 8} (linear x) Tr.∣ v ∣ₕ) p ∙∙ ⌣ₖ-0ₖ 4 8 (linear x)

Extension : Trivialization → Type₀
Extension h = Σ[ m ∈ (B.C →∙ K) ] ((v : typ J.Q.fib) → fst m (P.inr v) ≡ fibre-loop h v)

descend : (h : Trivialization) → PT.∥ Extension h ∥₁
descend h = PT.map glue (dim-sphere
  (λ x → refl ≡ fibre-loop h (fst J.bottom x))
  (λ x → isConnectedSubtr 5 6 (isConnectedPath 11
    (isConnectedPath 12 (isConnectedKn 11) _ _) _ _)))
  where
  glue : ((x : S₊ 4) → refl ≡ fibre-loop h (fst J.bottom x)) → Extension h
  glue fill = (out , refl) , (λ v → refl)
    where
    out : typ B.C → typ K
    out (P.inl tt) = refl
    out (P.inr v) = fibre-loop h v
    out (P.push x i) = fill x i

-- A realization on the entire relative quotient with its evaluation on
-- every fibre loop. This is the map whose degree on the attaching sphere
-- would pair the finite cup computation with the cyclic obstruction.
relative-mixed-map : PT.∥ Σ[ h ∈ Trivialization ] Extension h ∥₁
relative-mixed-map = PT.rec PT.squash₁ (λ h → PT.map (h ,_) (descend h)) trivialization
