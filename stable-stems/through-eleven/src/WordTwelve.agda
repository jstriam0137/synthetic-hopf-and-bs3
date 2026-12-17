{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordTwelve where

-- The sixth divided power of ΩS³ cannot detect an S¹². First use
-- integral coefficients to cancel six, then change coefficients.
-- This order is essential when the target has torsion.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq; equiv-proof)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; zero; snotz; predℕ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; sphereElim; ptSn)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.GroupStructure using (0ₕ; 0ₖ; coHomGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₕ-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (encode; connected)
open import StemSeven.JamesPowers using (mul; quintic; W)
open import JamesThreeLetterProduct using (linear)
open import NineJamesPowers using (sextic; sixth)
import NineJamesCoordinates
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)

private
  S = S₊ 12
  d = sextic ∘ fst encode

  abstract
    linear-zero : (x : coHom 2 S) → x ≡ 0ₕ 2
    linear-zero x = isoFunInjective (fst (Hⁿ-Sᵐ≅0 1 11 (λ p → snotz (cong predℕ (sym p))))) x _ refl

    cancel : (x y : coHom 12 S) → mul 6 x ≡ mul 6 y → x ≡ y
    cancel x y p = isoFunInjective (fst (Hⁿ-Sⁿ≅ℤ 11)) x y
      (·lCancel (pos 6) (fst h x) (fst h y)
        (ℤ·≡· (pos 6) (fst h x) ∙ sym (homPresℤ· h x (pos 6))
          ∙ cong (fst h) p ∙ homPresℤ· h y (pos 6)
          ∙ sym (ℤ·≡· (pos 6) (fst h y))) (λ q → snotz (cong abs q)))
      where
      h : GroupHom (coHomGr 12 S) ℤGroup
      h = GroupIso→GroupHom (Hⁿ-Sⁿ≅ℤ 11)

abstract
  spherical-zero : (f : S → L) → ST.∣ d ∘ f ∣₂ ≡ 0ₕ 12
  spherical-zero f = cancel _ _ (sym (sixth w)
    ∙ cong (_⌣ ST.∣ quintic ∘ w ∣₂) (linear-zero ST.∣ linear ∘ w ∣₂)
    ∙ 0ₕ-⌣ 2 10 ST.∣ quintic ∘ w ∣₂ ∙ sym (rUnitℤ· (coHomGr 12 S) (pos 6)))
    where
    w : S → W
    w = fst encode ∘ f

  all-coefficients : (A : AbGroup ℓ-zero) (u : L → EM A 12) (f : S → L) →
    T.∥ u ∘ f ≡ (λ _ → pt (EM∙ A 12)) ∥₁
  all-coefficients A u f = Iso.fun ST.PathIdTrunc₀Iso
    (cong (ST.map (_∘ f)) (sym (snd record-class))
      ∙ cong (ST.map (fst (fst record-class) ∘_)) (spherical-zero f)
      ∙ cong ST.∣_∣₂ (funExt λ _ → snd (fst record-class)))
    where
    record-class : Σ[ k ∈ (coHomK-ptd 12 →∙ EM∙ A 12) ] ST.∣ fst k ∘ d ∣₂ ≡ ST.∣ u ∣₂
    record-class = fst (equiv-proof (NineJamesCoordinates.On.U₁₂ A) ST.∣ u ∣₂)

module Quotient (X : Pointed₀) (c : isConnected 13 (typ X)) where
  private
    Y : Pointed₀
    Y = Tr.∥ typ X ∥ 14 , Tr.∣ pt X ∣ₕ
    cy : isConnected 13 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 13 1)) c

    abstract
      chart : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G 12 ≃∙ Y)
      chart = connected-truncated-model 10 Y cy (Tr.isOfHLevelTrunc 14)

      null : (u : L → typ Y) (f : S → L) → T.∥ ((t : S) → u (f t) ≡ pt Y) ∥₁
      null u f = T.map (λ h t → sym (secEq e (u (f t)))
        ∙ cong (fst e) (funExt⁻ h t) ∙ snd (snd chart))
        (all-coefficients (fst chart) (invEq e ∘ u) f)
        where
        e : EM (fst chart) 12 ≃ typ Y
        e = fst (snd chart)

  abstract
    vanish : (q : L → typ X) (f : S → L) → T.∥ ((t : S) → q (f t) ≡ pt X) ∥₁
    vanish q f = T.rec T.squash₁ (λ p → T.map (λ h → fst ∘ h)
      (Dim.sphere 12 (λ t → fiber (inc t) (Iso.fun (Tr.PathIdTruncIso 13) (p t)))
        (λ t → truncation-unit-connected 13 _))) (null (Tr.∣_∣ₕ ∘ q) f)
      where
      inc : (t : S) → q (f t) ≡ pt X → Tr.∥ q (f t) ≡ pt X ∥ 13
      inc t = Tr.∣_∣ₕ

open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
import Cubical.HITs.James.Inductive.Base as I
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import TorusSmallRestriction using (BT)
open import StemSeven.MooreJamesCell using (R; b; module Read; module J₂)
open import StemSeven.WordBundle using (Rstage; read; bundle; bottom)

-- The 12-connected approximation is enough on S¹², since the
-- remaining quotient is invisible to every sphere in this degree.
module Approximation {Y : Type₀} (i : Y → L) (ci : isConnectedFun 12 i) where
  private
    term : Y → Unit
    term _ = tt
    cy : isConnected 3 Y
    cy = connectedFunPresConnected 3 {f = i} connected (isConnectedFunSubtr 3 9 i ci)
    module BM = BlakersMassey□ term i 2 11 (isConnected→isConnectedFun 3 cy) ci
    module Q = Quotient (P.cofib∙ i) (isConnectedCofib 11 {f = i} ci)

  abstract
    lift : (f : S → L) → T.∥ Σ[ g ∈ (S → Y) ] i ∘ g ≡ f ∥₁
    lift f = T.rec T.squash₁ (λ p → T.map
      (λ h → (fst ∘ h) , funExt λ s → cong (snd ∘ fst) (snd (h s)))
      (Dim.sphere 12 (λ s → fiber BM.toPullback ((tt , f s) , sym (p s)))
        (λ s → BM.isConnected-toPullback _))) (Q.vanish P.inr f)

private
  J₅ = I.𝕁ames (S₊∙ 2) 5
  i₅ : J₅ → L
  i₅ = fst Read.∞≃Ω ∘ J₂.Stage.inl∞ 2 (sphereConnected 2) 5

  abstract
    c₅ : isConnectedFun 12 i₅
    c₅ = isConnectedComp _ _ 12 (isEquiv→isConnected _ (snd Read.∞≃Ω) 12)
      (J₂.Stage.isConnectedInl 2 (sphereConnected 2) 5)

    circle-lift : (f : S → L) → T.∥ ((t : S) → pt BT ≡ b (f t)) ∥₁
    circle-lift f = T.map (sphereElim 11 {A = λ t → pt BT ≡ b (f t)}
      (λ _ → isOfHLevelPlus 9 (isOfHLevelPath' 3 (hLevelEM ℤAbGroup 2) _ _)))
      (Dim.inhabited (isConnectedPath 1
        (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
          (pt BT) (b (f (ptSn 12)))))

abstract
  stage : (f : S → L) → T.∥ Σ[ g ∈ (S → Rstage 5) ] fst ∘ read ∘ g ≡ f ∥₁
  stage f = T.rec T.squash₁ (λ { (v , e) → T.map
    (λ h → (λ t → v t , h t) , e) (circle-lift (i₅ ∘ v)) }) (Approximation.lift i₅ c₅ f)

open import StemSeven.TwoCells using (Two)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.EnhancedChain as Chain

private
  Dimension : ℕ → Type₀ → Type₁
  Dimension = Dim.Dimension ℓ-zero

  point : (n : ℕ) → Dimension n Unit
  point zero = Dim.unit
  point (suc n) = Dim.weaken (point n)

  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    Dimension n X → Dimension (suc n) (P.cofib a)
  attach n a x = Dim.pushout n (λ _ → tt) a (Dim.sphere n) (point (suc n)) (Dim.weaken x)

  step : (n : ℕ) {X Y : Type₀} → T.∥ Two n X Y ∥₁ →
    T.∥ Dimension (suc n) X ∥₁ → T.∥ Dimension (suc (suc (suc n))) Y ∥₁
  step n = T.map2 λ { (u , v , e , _) x →
    Dim.along-equiv e (attach (suc (suc n)) v (attach (suc n) u x)) }

  abstract
    dimension : T.∥ Dimension 11 (Rstage 5) ∥₁
    dimension = step 8 (bundle 4) (step 6 (bundle 3) (step 4 (bundle 2)
      (step 2 (bundle 1) T.∣ Dim.along-equiv bottom (Dim.sphere 3) ∣₁)))

-- Every 12-connected presentation of the bundle admits the same
-- lifting, even if it is not the one used to build the finite stages.
module Presentation {Y : Type₀} (u : Y → R) (conn : isConnectedFun 12 u) where
  abstract
    lift : (f : S → L) → T.∥ Σ[ g ∈ (S → Y) ] fst ∘ u ∘ g ≡ f ∥₁
    lift f = T.rec T.squash₁ (λ d → T.map2 (λ { (v , e) h →
      (fst ∘ h ∘ v) , (funExt λ t → cong fst (snd (h (v t)))) ∙ e })
      (stage f) (d (λ x → fiber u (read x)) (λ x → conn (read x)))) dimension

Covers : Enhanced → Type₀
Covers e = (f : S → L) → T.∥ Σ[ g ∈ (S → P.cofib (Enhanced.a₁₀ e)) ]
  fst ∘ Enhanced.read e ∘ g ≡ f ∥₁

abstract
  covers : (e : Enhanced) → Covers e
  covers e = Presentation.lift (Enhanced.read e) (Enhanced.connected e)

  stages : T.∥ Σ[ e ∈ Enhanced ] Covers e ∥₁
  stages = T.map (λ e → e , covers e) Chain.stages
