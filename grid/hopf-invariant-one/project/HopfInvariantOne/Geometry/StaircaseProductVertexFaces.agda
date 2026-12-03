{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseProductVertexFaces where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙; rUnit)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Data.Nat using (ℕ; suc)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashFactorNaturality as Face
import HopfInvariantOne.Geometry.StaircaseFirstTrack as Head

flat : ∀ {ℓ} {T : Type ℓ} {z : T} {p q : z ≡ z} → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
flat ep eq = cong₂ _∙_ ep eq ∙ sym (rUnit refl)

private
  flat₃ : ∀ {ℓ} {T : Type ℓ} {z : T} {p q r : z ≡ z} → p ≡ refl → q ≡ refl → r ≡ refl → p ∙∙ q ∙∙ r ≡ refl
  flat₃ {z = z} a b c = (λ i → a i ∙∙ b i ∙∙ c i) ∙ (λ t → doubleCompPath-filler (refl {x = z}) refl refl (~ t))

-- Each displayed face is the actual image of one of the two native
-- pushout seams, evaluated at a product vertex of its smash source.
module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) where
  private
    grid = Grid.smashGrid X Y f g
    module S = Stair.Construction grid using (Stair; first; horizontal; horizontal-first; step-cocone)
    module D = Down.Construction grid using (step; step-first; module Next)
    open Stair.Grid grid renaming (horizontal to h; vertical to v)
  module Basic (i j : ℕ) (a : typ (X (suc i))) (b : typ (Y (suc j))) where
    private
      z : typ (Stair.Grid.D grid (suc i) (suc j))
      z = inr (a , b)
      u = h i (suc j)
      t = v (suc i) j
      c = S.first 0 i j
      l = S.horizontal 0 i j
      d = S.first 0 (suc i) j
      ev = λ (m : Stair.Grid.D grid (suc i) (suc j) →∙ S.Stair 0 i j) → m .fst z
      p = ∘∙-assoc c (v i j) u
      q = cong (c ∘∙_) (sym (square i j))
      r = sym (∘∙-assoc c (h i j) t)
      s = cong (_∘∙ t) (sym (S.horizontal-first 0 i j))
      w = ∘∙-assoc l d t
      qs : cong ev q ≡ refl
      qs = cong sym (Face.smash-square-core (f i) (g j) a b)
      ss : cong ev s ≡ refl
      ss = cong sym (cong-∙ (λ e → e .fst (t .fst z)) (∘∙-idˡ l) (sym (∘∙-idʳ l)) ∙ flat refl refl)
    abstract
      seam : cong (D.step 0 i j .fst) (push z) ≡ refl
      seam = cong-∙ ev p (q ∙ r ∙ s ∙ w) ∙ flat refl (cong-∙ ev q (r ∙ s ∙ w) ∙ flat qs
        (cong-∙ ev r (s ∙ w) ∙ flat refl (cong-∙ ev s w ∙ flat ss refl)))
  module Double (i j : ℕ) (a : typ (X (suc i))) (b : typ (Y (suc (suc j)))) where
    private
      z : typ (Stair.Grid.D grid (suc i) (suc (suc j)))
      z = inr (a , b)
      v' = v (suc i) (suc j)
      m = D.step 0 i j .fst
      module N = D.Next 0 i j (D.step 0 (suc i) j) (D.step-first 0 (suc i) j)
      f-span = h i (suc j) .fst
      g-span = (S.first 0 (suc i) j ∘∙ v (suc i) j) .fst
      lft : typ (S.Stair 1 i j)
      lft = inl (f-span (v' .fst z))
      rgt : typ (S.Stair 1 i j)
      rgt = inr (g-span (v' .fst z))
      left : lft ≡ lft
      left = λ k → inl {f = f-span} {g = g-span} (square i (suc j) (~ k) .fst z)
      mid : lft ≡ rgt
      mid = push {f = f-span} {g = g-span} (v' .fst z)
      right : rgt ≡ rgt
      right = λ k → inr {f = f-span} {g = g-span} (N.right-square (~ k) .fst z)
      a₀ = f i .fst a
      b₁ = g (suc j) .fst b
      lc : cong m left ≡ refl
      lc = cong (λ e → cong (λ x → m (inl x)) (sym e)) (Face.smash-square-core (f i) (g (suc j)) a b)
      mc : cong m mid ≡ refl
      mc = Basic.seam i j a b₁
      rc : cong m right ≡ refl
      rc = cong (λ e → cong (λ x → m (inr x)) (sym e))
        (N.right-square-point z ∙ Head.At.Base.track grid (suc i) j (v' .fst z))
    abstract
      seam : cong (λ x → m (D.step 1 i j .fst x)) (push z) ≡ refl
      seam = cong (cong m) (N.M.glue-computation z) ∙ cong-∙∙ m left mid right
        ∙ flat₃ {z = m lft} lc mc rc
