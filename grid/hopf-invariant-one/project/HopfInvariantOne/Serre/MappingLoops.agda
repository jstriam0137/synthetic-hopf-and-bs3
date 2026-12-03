{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.MappingLoops where

-- Actual coefficient identification for finite-precision Serre towers:
-- pi_q (F -> EM G (q+n)) is H^n(F;G).  The positive-degree result is
-- an equivalence of the actual homotopy and cohomology groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base
  using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; +ₖ-syntax)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1; ΩEM+1→EM; ΩEM+1→EM-refl; ΩEM+1→EM-hom)
open import Cubical.Homotopy.Loopspace
  using (Ω; Ω^_; Ω→; Ω≃∙; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (π; πGr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import Cubical.HITs.SetTruncation as ST

module Construction {ℓF ℓG : Level} (F : Type ℓF) (G : AbGroup ℓG) where

  Mapping : ℕ → Pointed (ℓ-max ℓF ℓG)
  Mapping n = (F → EM G n) , (λ _ → 0ₖ n)

  loop-iso : (n : ℕ) → Iso (typ (Ω (Mapping (suc n)))) (typ (Mapping n))
  loop-iso n .Iso.fun p x = ΩEM+1→EM n (λ i → p i x)
  loop-iso n .Iso.inv f i x = EM→ΩEM+1 n (f x) i
  loop-iso n .Iso.sec f = funExt λ x → Iso.ret (Iso-EM-ΩEM+1 n) (f x)
  loop-iso n .Iso.ret p i j x = Iso.sec (Iso-EM-ΩEM+1 n) (λ k → p k x) i j

  loop-equivalence : (n : ℕ) → Ω (Mapping (suc n)) ≃∙ Mapping n
  loop-equivalence n = isoToEquiv (loop-iso n) , funExt λ _ → ΩEM+1→EM-refl n

  loop-hom : (n : ℕ) (p q : typ (Ω (Mapping (suc n))))
    → loop-iso n .Iso.fun (p ∙ q)
      ≡ (λ x → loop-iso n .Iso.fun p x +[ n ]ₖ loop-iso n .Iso.fun q x)
  loop-hom n p q = funExt λ x →
    cong (ΩEM+1→EM n) (cong-∙ (λ f → f x) p q)
    ∙ ΩEM+1→EM-hom n (λ i → p i x) (λ i → q i x)

  iterated-loop-equivalence : (q n : ℕ)
    → (Ω^ q) (Mapping (q + n)) ≃∙ Mapping n
  iterated-loop-equivalence zero n = idEquiv∙ (Mapping n)
  iterated-loop-equivalence (suc q) n = compEquiv∙ (Ω≃∙ previous) (loop-equivalence n)
    where
    previous : (Ω^ q) (Mapping (suc (q + n))) ≃∙ Mapping (suc n)
    previous = subst (λ d → (Ω^ q) (Mapping d) ≃∙ Mapping (suc n))
      (+-suc q n) (iterated-loop-equivalence q (suc n))

  previous-equivalence : (q n : ℕ)
    → (Ω^ q) (Mapping (suc (q + n))) ≃∙ Mapping (suc n)
  previous-equivalence q n = subst (λ d → (Ω^ q) (Mapping d) ≃∙ Mapping (suc n))
    (+-suc q n) (iterated-loop-equivalence q (suc n))

  iterated-loop-hom : (q n : ℕ)
    (p r : typ ((Ω^ (suc q)) (Mapping (suc q + n))))
    → iterated-loop-equivalence (suc q) n .fst .fst (p ∙ r)
      ≡ (λ x → iterated-loop-equivalence (suc q) n .fst .fst p x
        +[ n ]ₖ iterated-loop-equivalence (suc q) n .fst .fst r x)
  iterated-loop-hom q n p r =
    cong (loop-iso n .Iso.fun) (Ω→pres∙ (≃∙map (previous-equivalence q n)) p r)
    ∙ loop-hom n
      (Ω→ (≃∙map (previous-equivalence q n)) .fst p)
      (Ω→ (≃∙map (previous-equivalence q n)) .fst r)

  homotopy-cohomology-iso : (q n : ℕ)
    → Iso (π q (Mapping (q + n))) (coHom n G F)
  homotopy-cohomology-iso q n = ST.setTruncIso
    (equivToIso (iterated-loop-equivalence q n .fst))

  homotopy-cohomology-equivalence : (q n : ℕ)
    → π q (Mapping (q + n)) ≃ coHom n G F
  homotopy-cohomology-equivalence q n = isoToEquiv (homotopy-cohomology-iso q n)

  homotopy-cohomology-group-equivalence : (q n : ℕ)
    → GroupEquiv (πGr q (Mapping (suc q + n))) (AbGroup→Group (coHomGr n G F))
  homotopy-cohomology-group-equivalence q n .fst = homotopy-cohomology-equivalence (suc q) n
  homotopy-cohomology-group-equivalence q n .snd = makeIsGroupHom
    (ST.elim2 (λ _ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
      (λ p r → cong ST.∣_∣₂ (iterated-loop-hom q n p r)))
