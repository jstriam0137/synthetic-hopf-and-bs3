{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReflectedDegree where

-- A degree map acts by its degree whenever the next suspension
-- reflects equality. The argument itself need not desuspend.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (source-degree; pinchMultiple-class; degree)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (Period)
import StemSeven.EtaPre as Pre
open import Cubical.HITs.Sn.Base using (S₊∙)
open ST using (∣_∣₂)

module At (m n : ℕ) where
  S = S₊∙ (suc n)
  E = suspMapπ'Hom {A = S} m
  G = π'Gr m S
  private
    D = suspMapπ'Hom {A = S} n
    ident = idfun∙ S

    abstract
      compute : (k : ℕ) (g : S₊∙ (suc m) →∙ S) →
        fst E ∣ degree n k ∘∙ g ∣₂ ≡ fst E (pos k ℤ[ G ]· ∣ g ∣₂)
      compute k g =
        let pre = Pre.With.At.by g (S₊∙ (suc (suc n)))
            Z = π'Gr (suc m) (S₊∙ (suc (suc n)))
        in cong ∣_∣₂ (suspend-composite-at n m (degree n k) g)
          ∙ cong (fst pre) (cong (fst D) (sym (pinchMultiple-class n k ident)) ∙ homPresℤ· D ∣ ident ∣₂ (pos k))
          ∙ homPresℤ· pre (fst D ∣ ident ∣₂) (pos k)
          ∙ cong (pos k ℤ[ Z ]·_) (cong ∣_∣₂ (sym (suspend-composite-at n m ident g))
            ∙ cong (fst E) (cong ∣_∣₂ (∘∙-idʳ g)))
          ∙ sym (homPresℤ· E ∣ g ∣₂ (pos k))

  module Given (mono : isInjective E) where
    abstract
      scale : (k : ℕ) (g : S₊∙ (suc m) →∙ S) → ∣ degree n k ∘∙ g ∣₂ ≡ pos k ℤ[ G ]· ∣ g ∣₂
      scale k g = isInjective→isMono E mono (compute k g)

      killed : {X : Pointed₀} (k : ℕ) (f : S →∙ X) → Period k (π'Gr n X) ∣ f ∣₂ →
        (x : fst G) → Period k (π'Gr m X) (fst (π'∘∙Hom m f) x)
      killed {X} k f t = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        let post = π'∘∙Hom m f in
        sym (homPresℤ· post ∣ g ∣₂ (pos k)) ∙ cong (fst post) (sym (scale k g))
          ∙ cong ∣_∣₂ (sym (∘∙-assoc f (degree n k) g))
          ∙ cong (ST.map (_∘∙ g)) (source-degree n k f ∙ t)
          ∙ cong ∣_∣₂ (constantPointed≡ (const∙ S X ∘∙ g) refl)
