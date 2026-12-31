{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreGapShift where

-- Propagate a single gap through the relative fibre of a sphere inclusion.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import CellObstruction using (Null)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import Cubical.Data.Nat using (ℕ; suc; _+_)

module At (d k m n : ℕ) {F : Type₀} (c : F) (j : S₊ d → F)
  (cj : isConnectedFun k j) (cc : isConnected (suc m) F) (A : AbGroup ℓ-zero)
  (hz : isOfHLevel (m + k) (EM A (suc n))) (cz : isConnected (3 + d) (EM A (suc n)))
  (gap : (f : F → EM A (suc n)) → Null f) where
  private
    Z = EM A (suc n)
    G = fiber j c

    module Test (a : Z) (r : G → a ≡ a) where
      Ext : F → Type₀
      Ext y = fiber (λ (a : Unit → Z) (_ : fiber j y) → a tt) (λ _ → a)
      level : (y : F) → isOfHLevel m (Ext y)
      level y = isOfHLevelPrecomposeConnected m k (λ _ → Z , hz) (λ _ → tt)
        (isConnected→isConnectedFun k (cj y)) _
      seed : Ext c
      seed = (λ _ → a) , funExt r
      module Choose = isConnectedPoint m cc level (c , seed)
      s = Choose.elim

      class : F → Z
      class y = fst (s y) tt
      trace : (f : F → Z) → ((x : S₊ d) → f (j x) ≡ a) → G → f c ≡ a
      trace f l (x , q) = sym (cong f q) ∙ l x

      l : (x : S₊ d) → class (j x) ≡ a
      l x = funExt⁻ (snd (s (j x))) (x , refl)
      point : (x : S₊ d) (y : F) (p : j x ≡ y) →
        sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p)
      point x y = J (λ y p → sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p))
        (sym (lUnit (l x)))

      abstract
        quiet : (f : F → Z) → Null f → (e : (x : S₊ d) → f (j x) ≡ a) → Null (trace f e)
        quiet f q = T.rec (isPropΠ λ _ → T.squash₁)
          (λ { (z , p) → subst (λ u → (e : (x : S₊ d) → u (j x) ≡ a) → Null (trace u e))
            (sym p) (λ e → T.map (λ m → e (ptSn d) ,
              funExt λ v → sym (lUnit _) ∙ m (fst v))
            (sphere d _ λ x → isConnectedPath (suc d)
              (isConnectedPath (2 + d) cz z a) (e x) (e (ptSn d)))) }) q

        quiet-seed : Null r
        quiet-seed = subst (λ u → Null (funExt⁻ (snd u))) Choose.β
          (subst Null (funExt λ x → point (fst x) c (snd x)) (quiet class (gap class) l))
  abstract
    vanish : (f : G → EM A n) → Null f
    vanish f = T.map (λ { (z , e) → Iso.inv i z , funExt λ v →
      sym (Iso.ret i (f v)) ∙ cong (Iso.inv i) (funExt⁻ e v) })
      (Test.quiet-seed _ (λ x → Iso.fun i (f x)))
      where
      i : Iso (EM A n) (0ₖ {G = A} (suc n) ≡ 0ₖ (suc n))
      i = Iso-EM-ΩEM+1 {G = A} n
