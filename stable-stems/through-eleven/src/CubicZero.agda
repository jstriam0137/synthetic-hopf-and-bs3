{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicZero where

private
  module CubicExtension where
    -- Classes in degrees twelve through fourteen on the cubic fibre
    -- extend over ΩS⁵. In this range the obstruction is detected at a point.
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
      (c : fiber h refl) (cf : isConnected 5 (fiber h refl))
      (cZ : isConnected 13 Z) (hZ : isOfHLevel 16 Z) where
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

          level : (z : F) → isOfHLevel 5 (E z)
          level z = isOfHLevelPrecomposeConnected 5 11 (λ _ → Z , hZ) (λ _ → x₀)
            (isConnectedPoint 11 (sphereConnected 11) x₀) _

          restricted : T.∥ a c ≡ b c ∥₁
          restricted = T.rec T.squash₁ (λ p → T.map
            (λ q i → (λ x → p i x) , λ r _ → q i r)
            (inhabited (isConnectedSubtr 1 10
                (isConnectedPathP 11 {A = λ i → p i x₀ ≡ t x₀ c}
                  (isConnectedPath 12 cZ _ _) _ _))))
            (inhabited (isConnectedPath 1 (section-connectivity 11 (sphere 11) 2 _
              (λ _ → cZ)) (λ x → t x c) (λ _ → t x₀ c)))

          abstract
            flat : T.∥ ((x : S₊ 11) → t x ≡ t x₀) ∥₁
            flat = T.map (λ q x → funExt λ z → cong (λ u → fst u x)
              (Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → c) 4
              (λ z → (a z ≡ b z) , isOfHLevelPath' 4 (level z) _ _)
              (isConnectedPoint 4 cf c)) (λ _ → q) z)) restricted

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
          e = elim.isIsoPrecompose σ 16
            (λ z → M z , isOfHLevelΠ 16 (λ _ → hZ))
            (isConnectedFunSubtr 16 8 σ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
          make : Sphere.Fill v′ → Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u)
          make f = (λ x → r (h x) (x , refl)) , λ u →
              (λ i → r (snd u i) (fst u , λ k → snd u (i ∧ k)))
              ∙ cong (λ g → g u) (sym (fromPathP (cong r at-base))
                ∙ cong (subst M at-base) (cong (λ s → s north) (Iso.sec e (Sphere.out v′ f)))
                ∙ substSubst⁻ M at-base v)
            where
            r : (z : V) → M z
            r = Iso.inv e (Sphere.out v′ f)

-- The cubic fibre has no cohomology in degrees eleven to fourteen.
-- Removing the eight-dimensional bottom stage gives an object
-- fourteen-connected in the classical indexing convention.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.Data.Sigma
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import CubicColumn using (Map; Agreement)
open import CubicFirst using (module Basis; module Domain)
open CubicExtension using (module On)
open import SevenRestriction using (u)
open import FiveClasses using (encode)
open import FiveRestriction using (U)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import CohomologyCoordinates using (realize)
import FourthWordPower as W
import CubicFirst

Zero : (n : ℕ) (X : Type₀) → Type₁
Zero n X = (A : AbGroup ℓ-zero) (g : X → EM A n) →
  T.∥ g ≡ (λ _ → pt (EM∙ A n)) ∥₁

module Fibre (h : Map) (p : Agreement h) (c : fiber (fst h) refl)
  (j : S₊ 4 → fiber (fst h) refl) (a : (x : S₊ 4) → fst (j x) ≡ toSusp (S₊∙ 4) x)
  (cj : isConnectedFun 8 j) where
  F = fiber (fst h) refl
  private
    abstract
      connected : isConnected 5 F
      connected = connectedFunPresConnected 5 {f = fst} (isConnectedPath 5 (sphereConnected 5) _ _)
        (isConnectedFunSubtr 5 7 fst (λ x → isConnectedRetractFromIso 12
          (invIso (Cubical.Data.Sigma.fiberProjIso _ (λ x → fst h x ≡ refl) x))
          (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)))

  abstract
    eleven : Zero 11 F
    eleven A = CubicFirst.At.Using.null h p A j a cj

    twelve : Zero 12 F
    twelve A g = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ e → sym (funExt t) ∙ cong (_∘ fst) e ∙
        funExt (λ x → cong (fst (f v) ∘ u) (snd x) ∙ cong (fst (f v)) u-zero ∙ snd (f v)))
      (Iso.fun ST.PathIdTrunc₀Iso (sym (secEq B ST.∣ v ∣₂) ∙ cong (ST.map (fst (f v) ∘_)) (sym p))) })
      (On.extend (fst h) c connected (isConnectedEM {G' = A} 12)
        (isOfHLevelPlus 2 (hLevelEM A 12)) g)
      where
      B : (coHomK-ptd 12 →∙ EM∙ A 12) ≃ ST.∥ (U → EM A 12) ∥₂
      B = realize 12 (W.cubic ∘ fst encode) (EM∙ A 12) , Basis.basis A
      f : (U → EM A 12) → coHomK-ptd 12 →∙ EM∙ A 12
      f v = invEq B ST.∣ v ∣₂
      u-zero : u refl ≡ pt (coHomK-ptd 12)
      u-zero = cong u (sym (snd (Cubical.HITs.Susp.toSuspPointed (S₊∙ 12)))) ∙ SevenRestriction.letter _

    thirteen : Zero 13 F
    thirteen A g = T.rec T.squash₁ (λ { (v , t) → T.map (λ q → sym (funExt t) ∙ cong (_∘ fst) q)
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 0 2 refl)
        ST.∣ v ∣₂ ST.∣ (λ _ → pt (EM∙ A 13)) ∣₂)) })
      (On.extend (fst h) c connected (isConnectedSubtr 13 1 (isConnectedEM {G' = A} 13))
        (isOfHLevelSuc 15 (hLevelEM A 13)) g)

    fourteen : Zero 14 F
    fourteen A g = T.rec T.squash₁ (λ { (v , t) → T.map (λ q → sym (funExt t) ∙ cong (_∘ fst) q)
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 1 1 refl)
        ST.∣ v ∣₂ ST.∣ (λ _ → pt (EM∙ A 14)) ∣₂)) })
      (On.extend (fst h) c connected (isConnectedSubtr 13 2 (isConnectedEM {G' = A} 14))
        (hLevelEM A 14) g)
