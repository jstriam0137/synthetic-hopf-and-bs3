{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicCoordinate where

-- A pointed map K(ℤ,n) → K(A,n) has a single coefficient. It
-- suffices to equalize a pair of elements of A to equalize any pair
-- of these maps. The same choice works on the whole source.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.S1 using (base; loop)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (sphereFunIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; EMFun-EM→ΩEM+1; inducedFun-EM; inducedFun-EM0ₖ)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import CyclicSections using (Equalized)

private
  reflect : (n : ℕ) {Y : Pointed₀} {Z : Type₀} (d : typ Y → Z)
    (u v : S₊∙ n →∙ Ω Y) → ((x : S₊ n) → cong d (fst u x) ≡ cong d (fst v x))
    → d ∘ fst (Iso.fun (sphereFunIso {A = Y} n) u) ≡ d ∘ fst (Iso.fun (sphereFunIso n) v)
  reflect zero d u v e = funExt λ { base → refl ; (loop i) j → e false j i }
  reflect (suc n) d u v e = funExt λ { north → refl ; south → refl ; (merid x i) j → e x j i }

module On (A : AbGroup ℓ-zero) (I : Type₀) (B : I → AbGroup ℓ-zero)
  (q : (i : I) → AbGroupHom A (B i)) (all : (x y : fst A) → Equalized (λ i → fst (q i)) x y) where
  private
    act : (i : I) (n : ℕ) → EM A n → EM (B i) n
    act i = inducedFun-EM (q i)
    sphere : (n : ℕ) → Type₀
    sphere n = S₊∙ n →∙ EM∙ A n

    module Step (n : ℕ) where
      e = Iso-EM-ΩEM+1 {G = A} n
      a = sphereFunIso {A = EM∙ A (suc n)} n

      lower : sphere (suc n) → sphere n
      fst (lower f) = Iso.inv e ∘ fst (Iso.inv a f)
      snd (lower f) = cong (Iso.inv e) (snd (Iso.inv a f) ∙ sym (EM→ΩEM+1-0ₖ n)) ∙ Iso.ret e _

      move : (i : I) → EM (B i) n → act i (suc n) (pt (EM∙ A (suc n))) ≡ act i (suc n) (pt (EM∙ A (suc n)))
      move i t = transport (λ j → inducedFun-EM0ₖ {ϕ = q i} (suc n) (~ j) ≡
        inducedFun-EM0ₖ {ϕ = q i} (suc n) (~ j)) (Iso.fun (Iso-EM-ΩEM+1 {G = B i} n) t)

      natural : (i : I) (f : sphere (suc n)) (x : S₊ n) →
        move i (act i n (fst (lower f) x))
          ≡ cong (act i (suc n)) (fst (Iso.inv a f) x)
      natural i f x = fromPathP (EMFun-EM→ΩEM+1 {ϕ = q i} n (fst (lower f) x))
        ∙ cong (cong (act i (suc n))) (Iso.sec e _)

      raise : (i : I) (f g : sphere (suc n)) → act i n ∘ fst (lower f) ≡ act i n ∘ fst (lower g)
        → act i (suc n) ∘ fst f ≡ act i (suc n) ∘ fst g
      raise i f g p = cong (λ z → act i (suc n) ∘ fst z) (sym (Iso.sec a f))
        ∙ reflect n (act i (suc n)) (Iso.inv a f) (Iso.inv a g)
          (λ x → sym (natural i f x) ∙ cong (move i) (funExt⁻ p x)
            ∙ natural i g x)
        ∙ cong (λ z → act i (suc n) ∘ fst z) (Iso.sec a g)

    same : (n : ℕ) (f g : sphere n) → Equalized (λ i z → act i n ∘ fst z) f g
    same zero f g = T.map (λ { (i , p) → i , funExt λ { false → p
      ; true → cong (fst (q i)) (snd f ∙ sym (snd g)) } }) (all (fst f false) (fst g false))
    same (suc n) f g = T.map (λ { (i , p) → i , Step.raise n i f g p })
      (same n (Step.lower n f) (Step.lower n g))

  abstract
    equalize : (n : ℕ) (f g : coHomK-ptd (suc n) →∙ EM∙ A (suc n))
      → Equalized (λ i z → act i (suc n) ∘ fst z) f g
    equalize n f g = T.map (λ { (i , p) → i ,
      funExt (Tr.elim (λ z → isOfHLevelPath _ (hLevelEM (B i) (suc n)) _ _) (funExt⁻ p)) })
      (same (suc n) (fst f ∘ Tr.∣_∣ₕ , snd f) (fst g ∘ Tr.∣_∣ₕ , snd g))
