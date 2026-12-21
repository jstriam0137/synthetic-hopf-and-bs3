{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthGapNext where

private
  module JamesExtension where
    -- Degree-20 classes on the fibre of ΩS⁷ → ΩS¹³ extend to ΩS⁷.
    -- The only obstruction is a map S¹¹ → (F → Z), detected on S⁶.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.HLevels hiding (extend)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; toSusp; toSuspPointed)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected
    open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere; inhabited)
    open import StemSeven.JamesDimension using (section-connectivity)

    module On {U Z : Type₀} (h : U → typ (Ω (S₊∙ 13)))
      (j : S₊ 6 → fiber h refl) (cj : isConnectedFun 17 j)
      (cZ : isConnected 20 Z) (hZ : isOfHLevel 22 Z) where
      private
        F = fiber h refl
        V = typ (Ω (S₊∙ 13))
        M : V → Type₀
        M v = fiber h v → Z
        x₀ = ptSn 11

        module At (t : S₊ 11 → F → Z) where
          E : F → Type₀
          E z = fiber (λ (a : S₊ 11 → Z) (_ : Unit) → a x₀) (λ _ → t x₀ z)
          a b : (z : F) → E z
          a z = (λ x → t x z) , refl
          b z = (λ _ → t x₀ z) , refl

          level : (z : F) → isOfHLevel 11 (E z)
          level z = isOfHLevelPrecomposeConnected 11 11 (λ _ → Z , hZ) (λ _ → x₀)
            (isConnectedPoint 11 (sphereConnected 11) x₀) _

          restricted : T.∥ ((z : S₊ 6) → a (j z) ≡ b (j z)) ∥₁
          restricted = T.rec T.squash₁ (λ p → T.map
            (λ q z i → (λ x → p i x z) , λ r _ → q z i r)
            (sphere 6 (λ z → PathP (λ i → p i x₀ z ≡ t x₀ (j z)) refl refl)
              (λ z → isConnectedSubtr 7 11
                (isConnectedPathP 18 {A = λ i → p i x₀ z ≡ t x₀ (j z)}
                  (isConnectedPath 19 cZ _ _) _ _))))
            (inhabited (isConnectedSubtr 1 1 (isConnectedPath 2 (section-connectivity 11 (sphere 11) 3 _
              (λ x → section-connectivity 6 (sphere 6) 14 _ (λ _ → cZ)))
              (λ x z → t x (j z)) (λ x z → t x₀ (j z)))))

          abstract
            flat : T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁
            flat = T.map (λ q x → funExt λ z → cong (λ u → fst u x)
              (Iso.inv (elim.isIsoPrecompose j 10
              (λ z → (a z ≡ b z) , isOfHLevelPath' 10 (level z) _ _)
              (isConnectedFunSubtr 10 7 j cj)) q z)) restricted

        σ = toSusp (S₊∙ 12)
        at-base = snd (toSuspPointed (S₊∙ 12))
        N = M ∘ σ

        quiet : (v : V) → v ≡ refl → (t : S₊ 11 → M v) → T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁
        quiet v p = subst (λ w → (t : S₊ 11 → M w) → T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁)
          (sym p) At.flat
        module Sphere (v : N north) where
          edge : S₊ 11 → N south
          edge x = subst N (merid x) v
          l = merid x₀
          compare = subst⁻ N l ∘ edge
          Fill = (x : S₊ 11) → PathP (λ i → N (merid x i)) v (edge x₀)
          along : T.∥ Fill ∥₁
          along = T.map (λ p x → toPathP
            (sym (substSubst⁻ N l (edge x)) ∙ cong (subst N l) (p x) ∙ substSubst⁻ N l (edge x₀)))
            (quiet _ at-base compare)

          out : Fill → (x : S₊ 12) → N x
          out f north = v
          out f south = edge x₀
          out f (merid x i) = f x i

      abstract
        extend : (v : F → Z) → T.∥ Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u) ∥₁
        extend v = T.map make (Sphere.along v′)
          where
          v′ : N north
          v′ = subst⁻ M at-base v
          e : Iso ((z : V) → M z) ((x : S₊ 12) → N x)
          e = elim.isIsoPrecompose σ 22
            (λ z → M z , isOfHLevelΠ 22 (λ _ → hZ))
            (isConnectedFunSubtr 22 2 σ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
          make : Sphere.Fill v′ → Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u)
          make f = (λ x → r (h x) (x , refl)) , λ u →
              (λ i → r (snd u i) (fst u , λ k → snd u (i ∧ k)))
              ∙ cong (λ g → g u) (sym (fromPathP (cong r at-base))
                ∙ cong (subst M at-base) (cong (λ s → s north) (Iso.sec e (Sphere.out v′ f)))
                ∙ substSubst⁻ M at-base v)
            where
            r : (z : V) → M z
            r = Iso.inv e (Sphere.out v′ f)

-- The first comparison fibre has a gap in degree twenty. This
-- removes degree nineteen from its relative fibre, with all coefficients.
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
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isConnectedEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import CellObstruction using (Null)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import SevenRestriction using (U; V; module Domain)

module Over (h : U → V) (c : fiber h refl) (j : S₊ 6 → fiber h refl)
    (cj : isConnectedFun 17 j) (cc : isConnected 6 (fiber h refl)) (A : AbGroup ℓ-zero) where
  private
    Z = EM A 20
    F = fiber h refl
    G = fiber j c

    abstract
      gap : (f : F → Z) → Null f
      gap f = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ q → v (fst c) , sym (funExt t) ∙ cong (λ g x → g (fst x)) q)
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 1 3 refl)
          ST.∣ v ∣₂ ST.∣ (λ _ → v (fst c)) ∣₂)) })
        (JamesExtension.On.extend h j cj (isConnectedSubtr 20 1 (isConnectedEM {G' = A} 20)) (hLevelEM A 20) f)

    module Test (a : Z) (r : G → a ≡ a) where
      Ext : F → Type₀
      Ext y = fiber (λ (a : Unit → Z) (_ : fiber j y) → a tt) (λ _ → a)
      level : (y : F) → isOfHLevel 5 (Ext y)
      level y = isOfHLevelPrecomposeConnected 5 17 (λ _ → Z , hLevelEM A 20) (λ _ → tt)
        (isConnected→isConnectedFun 17 (cj y)) _
      seed : Ext c
      seed = (λ _ → a) , funExt r
      module Choose = isConnectedPoint 5 cc level (c , seed)
      s = Choose.elim

      class : F → Z
      class y = fst (s y) tt
      trace : (f : F → Z) → ((x : S₊ 6) → f (j x) ≡ a) → G → f c ≡ a
      trace f l (x , q) = sym (cong f q) ∙ l x

      l : (x : S₊ 6) → class (j x) ≡ a
      l x = funExt⁻ (snd (s (j x))) (x , refl)
      point : (x : S₊ 6) (y : F) (p : j x ≡ y) →
        sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p)
      point x y = J (λ y p → sym (cong class p) ∙ l x ≡ funExt⁻ (snd (s y)) (x , p))
        (sym (lUnit (l x)))

      abstract
        quiet : (f : F → Z) → Null f → (e : (x : S₊ 6) → f (j x) ≡ a) → Null (trace f e)
        quiet f q = T.rec (isPropΠ λ _ → T.squash₁)
          (λ { (z , p) → subst (λ u → (e : (x : S₊ 6) → u (j x) ≡ a) → Null (trace u e))
            (sym p) (λ e → T.map (λ m → e (ptSn 6) ,
              funExt λ v → sym (lUnit _) ∙ m (fst v))
            (sphere 6 _ λ x → isConnectedSubtr 7 12 (isConnectedPath 19
              (isConnectedPath 20 (isConnectedEM {G' = A} 20) z a) (e x) (e (ptSn 6))))) }) q

        quiet-seed : Null r
        quiet-seed = subst (λ u → Null (funExt⁻ (snd u))) Choose.β
          (subst Null (funExt λ x → point (fst x) c (snd x)) (quiet class (gap class) l))
  abstract
    vanish : (f : G → EM A 19) → Null f
    vanish f = T.map (λ { (z , e) → Iso.inv i z , funExt λ v →
      sym (Iso.ret i (f v)) ∙ cong (Iso.inv i) (funExt⁻ e v) })
      (Test.quiet-seed _ (λ x → Iso.fun i (f x)))
      where
      i : Iso (EM A 19) (0ₖ {G = A} 20 ≡ 0ₖ 20)
      i = Iso-EM-ΩEM+1 {G = A} 19
