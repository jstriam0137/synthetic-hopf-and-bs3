{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhTransgression where

-- A map of the second fibre to ΩZ determines a class on F.
-- Test that class on the relative sphere obtained from the two
-- hemispheres of a suspended representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import CellObstruction using (Null)

cap : {Z : Type₀} {a b : Z} → (S₊ 17 → a ≡ b) → S₊ 18 → Z
cap {a = a} r north = a
cap {b = b} r south = b
cap r (merid x i) = r x i

module On {F : Type₀} (j : S₊ 6 → F) (c : F) where
  G = fiber j c

  module _ {Z : Type₀} where
    trace : (f : F → Z) (z : Z) → ((x : S₊ 6) → f (j x) ≡ z) → G → f c ≡ z
    trace f z e (x , q) = sym (cong f q) ∙ e x

    Quiet : (F → Z) → Type₀
    Quiet f = (z : Z) (e : (x : S₊ 6) → f (j x) ≡ z) (v : S₊ 17 → G) →
      Null (cap (trace f z e ∘ v))

    prop : (f : F → Z) → isProp (Quiet f)
    prop f = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → T.squash₁

    private
      adjust : (a b : Z) (p : a ≡ b) → cap (λ _ → p) ≡ (λ _ → a)
      adjust a b = J (λ y p → cap (λ _ → p) ≡ (λ _ → a))
        (funExt λ { north → refl ; south → refl ; (merid x i) → refl })

    abstract
      constant : isConnected 19 Z → (a : Z) → Quiet (λ _ → a)
      constant con a z e v = T.map (λ k → a , cong cap
        (funExt λ x → sym (lUnit (e (fst (v x)))) ∙ k (fst (v x))) ∙ adjust a z (e (ptSn 6)))
        (sphere 6 (λ x → e x ≡ e (ptSn 6)) (λ x → isConnectedSubtr 7 10
          (isConnectedPath 17 (isConnectedPath 18 con a z) _ _)))

  module Post {Z W : Type₀} (g : Z → W) (f : F → Z) where
    abstract
      compare : (z : Z) (e : (x : S₊ 6) → f (j x) ≡ z) (v : S₊ 17 → G) →
        g ∘ cap (trace f z e ∘ v) ≡ cap (trace (g ∘ f) (g z) (λ x → cong g (e x)) ∘ v)
      compare z e v = funExt λ { north → refl ; south → refl
        ; (merid x i) → λ k → cong-∙ g (sym (cong f (snd (v x)))) (e (fst (v x))) k i }

      reflect : ((w : S₊ 18 → Z) → Null (g ∘ w) → Null w) → Quiet (g ∘ f) → Quiet f
      reflect r q z e v = r _ (subst Null (sym (compare z e v)) (q (g z) (λ x → cong g (e x)) v))

      preserve : isConnected 19 Z → isConnected 19 W → Quiet f → Quiet (g ∘ f)
      preserve p q r z e v = T.rec T.squash₁ (λ u →
        subst (λ b → (e : (x : S₊ 6) → g (f (j x)) ≡ b) → Null (cap (trace (g ∘ f) b e ∘ v)))
          u (apply (f c)) e) (SyntheticGeometry.Cellular.HomotopyDimension.inhabited
            (isConnectedSubtr 1 17 (isConnectedPath 18 q (g (f c)) z)))
        where
        apply : (a : Z) (w : (x : S₊ 6) → g (f (j x)) ≡ g a) →
          Null (cap (trace (g ∘ f) (g a) w ∘ v))
        apply a w = T.rec T.squash₁ (λ d → T.rec T.squash₁ (λ k →
          subst (λ u → Null (cap (trace (g ∘ f) (g a) u ∘ v))) (funExt k)
            (subst Null (compare a d v) (T.map (λ { (x , e) → g x , cong (g ∘_) e })
              (r a d v))))
          (sphere 6 (λ x → cong g (d x) ≡ w x)
            (λ x → isConnectedSubtr 7 10 (isConnectedPath 17 (isConnectedPath 18 q _ _) _ _))))
          (sphere 6 (λ x → f (j x) ≡ a) (λ x → isConnectedSubtr 7 11
            (isConnectedPath 18 p _ _)))

  module Test (cj : isConnectedFun 17 j) (cc : isConnected 4 F)
    {Z : Type₀} (hZ : isOfHLevel 20 Z) (a z : Z) (r : G → a ≡ z) where
    private
      Ext : F → Type₀
      Ext y = fiber (λ (a : Unit → Z) (_ : fiber j y) → a tt) (λ _ → z)
      level : (y : F) → isOfHLevel 3 (Ext y)
      level y = isOfHLevelPrecomposeConnected 3 17 (λ _ → Z , hZ) (λ _ → tt)
        (isConnected→isConnectedFun 17 (cj y)) _
      seed : Ext c
      seed = (λ _ → a) , funExt r
      module Choose = isConnectedPoint 3 cc level (c , seed)
      s = Choose.elim

    class : F → Z
    class y = fst (s y) tt

    private
      l : (x : S₊ 6) → class (j x) ≡ z
      l x = funExt⁻ (snd (s (j x))) (x , refl)

      point : (x : S₊ 6) (y : F) (p : j x ≡ y) →
        sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p)
      point x y = J (λ y p → sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p))
        (sym (lUnit (l x)))

    abstract
      vanishing : Quiet class → (v : S₊ 17 → G) → Null (cap (r ∘ v))
      vanishing q v = subst Null
        (cong cap (funExt λ x → point (fst (v x)) c (snd (v x)))
          ∙ cong (λ u → cap (funExt⁻ (snd u) ∘ v)) Choose.β)
        (q z l v)
