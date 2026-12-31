{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PlaneComplement where

-- For a nonzero binary functional on the plane, keep the coordinate
-- complementary to the first axis on which it is nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open IsGroupHom

Bit = ℤGroup/ 2
Plane = DirProd Bit Bit
zero : fst Bit
zero = 0 , tt
one : fst Bit
one = 1 , tt

abstract
  both : (x : fst Bit) → (x ≡ zero) ⊎ (x ≡ one)
  both = ℤ/2-elim (inl refl) (inr refl)

module At {B : Group₀} (d : GroupHom Plane B) (b : fst B)
  (live : ¬ (b ≡ GroupStr.1g (snd B)))
  (nonzero : ¬ ((v : fst Plane) → isInKer d v))
  (cases : (v : fst Plane) → isInKer d v ⊎ (fst d v ≡ b)) where
  private
    module G = GroupStr (snd B)
    module P = GroupStr (snd Plane)
    module Q = GroupStr (snd Bit)
    left right : fst Plane
    left = one , zero
    right = zero , one

    abstract
      other : isInKer d left → fst d right ≡ b
      other z = Sum.rec clash (λ p → p) (cases right)
        where
        clash : isInKer d right → fst d right ≡ b
        clash t = Empty.rec (nonzero λ { (x , y) → cong (fst d) (sym (≡-× (Q.·IdR x) (Q.·IdL y))) ∙ pres· (snd d) (x , zero) (zero , y)
          ∙ cong₂ G._·_ (ℤ/2-elim {A = λ v → isInKer d (v , zero)} (pres1 (snd d)) z x)
            (ℤ/2-elim {A = λ v → isInKer d (zero , v)} (pres1 (snd d)) t y)
          ∙ G.·IdR _ })

  record Data : Type₀ where
    field
      coord : GroupHom Plane Bit
      detect : (v : fst Plane) → isInKer d v → isInKer coord v → v ≡ P.1g
      correct : (v : fst Plane) → Σ[ u ∈ fst Plane ] (fst d u ≡ fst d v) × (fst coord u ≡ one)

  private
    module By (c : GroupHom Plane Bit) (i j : fst Plane)
        (k : fst d i ≡ b) (p : isInKer c i) (q : fst c j ≡ one)
        (line : (v : fst Plane) → isInKer c v → (v ≡ P.1g) ⊎ (v ≡ i)) where
      abstract
        detect : (v : fst Plane) → isInKer d v → isInKer c v → v ≡ P.1g
        detect v x t = Sum.rec (λ z → z) (λ r → Empty.rec
          (live (sym k ∙ cong (fst d) (sym r) ∙ x))) (line v t)

        adjust : (u : fst Plane) → Σ[ v ∈ fst Plane ] (fst d v ≡ fst d u) × (fst c v ≡ one)
        adjust u = Sum.rec choose (λ t → u , refl , t) (both (fst c u))
          where
          Goal : Type₀
          Goal = Σ[ v ∈ fst Plane ] (fst d v ≡ fst d u) × (fst c v ≡ one)
          step : fst c u ≡ zero → (a : fst Plane) → isInKer d a → fst c a ≡ one → Goal
          step z a r e = a P.· u , pres· (snd d) a u ∙ cong (G._· fst d u) r ∙ G.·IdL _ ,
            pres· (snd c) a u ∙ cong₂ (GroupStr._·_ (snd Bit)) e z
          choose : fst c u ≡ zero → Goal
          choose z = Sum.rec (λ t → step z j t q) (λ t →
            step z (j P.· P.inv i)
              (pres· (snd d) j (P.inv i) ∙ cong₂ G._·_ (t ∙ sym k) (presinv (snd d) i)
                ∙ G.·InvR _)
              (pres· (snd c) j (P.inv i) ∙ cong₂ (GroupStr._·_ (snd Bit)) q
                (presinv (snd c) i ∙ cong (GroupStr.inv (snd Bit)) p))) (cases j)

      result : Data
      Data.coord result = c
      Data.detect result = detect
      Data.correct result = adjust

    first : GroupHom Plane Bit
    first = fst , makeIsGroupHom (λ _ _ → refl)
    second : GroupHom Plane Bit
    second = snd , makeIsGroupHom (λ _ _ → refl)

  result : Data
  result = Sum.rec (λ z → By.result first right left (other z) refl refl λ { (x , y) p →
      Sum.map (≡-× p) (≡-× p) (both y) })
    (λ t → By.result second left right t refl refl λ { (x , y) p →
      Sum.map (λ z → ≡-× z p) (λ z → ≡-× z p) (both x) }) (cases left)
