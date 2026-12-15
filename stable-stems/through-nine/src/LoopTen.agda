{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopTen where

-- The ten-skeleton of the circle bundle over ΩS³ suffices to represent
-- π₁₁(S³). Keep one more degree of connectivity than in the ninth sphere
-- calculation, and identify the readout as suspension followed by evaluation.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; suspFunComp)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.CellChain using (Chain; module On)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.EtaPre using (module With)
open import SuspensionImage using (module Descent)

S = π'Gr 10 (S₊∙ 3)

Represents : {X : Type₀} → (X → L) → Type₀
Represents {X} f = (x : fst S) → T.∥ Σ[ y ∈ (S₊ 10 → X) ] Sphere.value 9 (f ∘ y) ≡ x ∥₁

adj : {A : Type₀} → (A → L) → Susp A → S₊ 3
adj f north = north
adj f south = north
adj f (merid x i) = f x i

private
  adj-iso = botᵣIso {A = S₊∙ 2} 10

  abstract
    lift-circle : (y : S₊ 10 → L) → T.∥ Σ[ z ∈ (S₊ 10 → R) ] fst ∘ z ≡ y ∥₁
    lift-circle y = Tr.rec T.squash₁ (λ p → T.∣ (λ i → y i , h p i) , refl ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
        (pt BT) (b (y (ptSn 10)))))
      where
      F : S₊ 10 → Type₀
      F i = pt BT ≡ b (y i)
      h : F (ptSn 10) → (i : S₊ 10) → F i
      h = sphereElim 9 {A = F} (λ i → isOfHLevelPlus 7 (isOfHLevelPath' 3
        (Tr.isOfHLevelTrunc 4) (pt BT) (b (y i))))

    connected-R : isConnected 2 R
    connected-R = connected-sigma 2
      (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
      (λ x → isConnectedPath 2 (isConnectedEM {G' = ℤAbGroup} 2) (pt BT) (b x))

    -- Normalization translates a whole family of loops by the inverse
    -- of the loop at the basepoint. Connectivity makes this translation
    -- invisible on pointed homotopy classes.
    represented : (f : S₊ 10 → L) → Sphere.value 9 f ≡ ST.∣ adj f , refl ∣₂
    represented f = Tr.rec (ST.squash₂ _ _) (λ e →
      cong ST.∣_∣₂ (ΣPathP ((funExt λ
        { north → refl ; south → refl
        ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i })
        , refl)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (f (ptSn 10)) refl))

    six : (r : S₊∙ 11 →∙ S₊∙ 3) →
      fst Descent.sixfold ST.∣ r ∣₂ ≡ ST.∣ up 6 (fst r) , refl ∣₂
    six r =
      let a = suspMap 10 r
          c = suspMap 11 a
          d = suspMap 12 c
          e = suspMap 13 d
          g = suspMap 14 e
      in cong ST.∣_∣₂ (sym (With.to-normal g) ∙ cong With.straight
        (sym (With.to-normal e) ∙ cong With.straight
        (sym (With.to-normal d) ∙ cong With.straight
        (sym (With.to-normal c) ∙ cong With.straight
        (sym (With.to-normal a) ∙ cong With.straight (sym (With.to-normal r)))))))

abstract
  lift-along : {A : Type₀} (f : A → L) (y : S₊ 10 → A) →
    fst Descent.sixfold (Sphere.value 9 (f ∘ y)) ≡ ST.∣ up 6 (adj f) ∘ up 7 y , refl ∣₂
  lift-along f y =
    let l : adj (f ∘ y) ≡ adj f ∘ suspFun y
        l = funExt λ { north → refl ; south → refl ; (merid a i) → refl }
        q = cong (up 5) l ∙ compose 5 (adj f) (suspFun y)
        straight : (S₊ 16 → S₊ 8) → (S₊∙ 17 →∙ S₊∙ 9)
        straight z = suspFun z , refl
    in cong (fst Descent.sixfold) (represented (f ∘ y))
      ∙ six (adj (f ∘ y) , refl)
      ∙ cong (λ z → ST.∣ straight z ∣₂) q
      ∙ cong ST.∣_∣₂ (ΣPathP (suspFunComp (up 5 (adj f)) (up 6 y) , refl))

module Evaluation (A : Pointed₀) (f : typ A → L) where
  module U = Read.Along 9 A f
  evaluate : Susp∙ (typ A) →∙ S₊∙ 3
  evaluate = adj f , refl

  readout : GroupHom (π'Gr 9 A) S
  readout = compGroupHom (suspMapπ'Hom 9) (π'∘∙Hom 10 evaluate)

  private
    compare : (u : S₊∙ 10 →∙ A) →
      evaluate ∘∙ suspMap 9 u ≡ Iso.fun adj-iso (U.normalize ∘∙ u)
    compare u = ΣPathP (funExt pointwise , sym (rUnit refl))
      where
      pointwise : (z : S₊ 11) → fst (evaluate ∘∙ suspMap 9 u) z
        ≡ fst (Iso.fun adj-iso (U.normalize ∘∙ u)) z
      pointwise north = refl
      pointwise south = refl
      pointwise (merid x i) j =
        cong-∙ (fst evaluate) (merid (fst u x)) (sym (merid (pt A))) j i

  abstract
    agrees : (x : π' 10 A) → fst readout x ≡ fst U.read x
    agrees = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ u → cong ST.∣_∣₂ (compare u))

    natural : (u : S₊∙ 10 →∙ A) → Sphere.value 9 (f ∘ fst u) ≡ fst readout ST.∣ u ∣₂
    natural u = U.natural u ∙ sym (agrees ST.∣ u ∣₂)

    surjective : isConnected 2 (typ A) → Represents f → isSurjective readout
    surjective conn represents x = T.rec T.squash₁ (λ { (y , eq) →
      Tr.rec T.squash₁ (λ p → T.∣ ST.∣ y , p ∣₂ , sym (natural (y , p)) ∙ eq ∣₁)
        (fst (isConnectedPath 1 conn (y (ptSn 10)) (pt A))) }) (represents x)

module For (t : Chain R) where
  open On t
  X = P.cofib∙ a₉
  proj : X₁₀ → L
  proj = fst ∘ link
  open Evaluation X proj public

  abstract
    covers-ten : isConnectedFun 11 link
    covers-ten = isConnectedComp read P.inr 11 (isConnectedFunSubtr 11 1 read connected)
      (inrConnected 11 (λ _ → tt) a₁₀ (isConnected→isConnectedFun 11 (sphereConnected 10)))

    conn : isConnected 2 X₁₀
    conn = connectedFunPresConnected 2 connected-R (isConnectedFunSubtr 2 9 link covers-ten)

    lift-ten : (y : S₊ 10 → R) → T.∥ Σ[ z ∈ (S₊ 10 → X₁₀) ] link ∘ z ≡ y ∥₁
    lift-ten y = T.map (λ h → (λ i → fst (h i)) , funExt λ i → snd (h i))
      (Dim.sphere 10 (λ i → fiber link (y i)) (λ i → covers-ten (y i)))

    lift-loops : (y : S₊ 10 → L) → T.∥ Σ[ z ∈ (S₊ 10 → X₁₀) ] proj ∘ z ≡ y ∥₁
    lift-loops y = T.rec T.squash₁ (λ { (u , p) → T.map
      (λ { (z , q) → z , cong (fst ∘_) q ∙ p }) (lift-ten u) }) (lift-circle y)

    represent : Represents proj
    represent = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      T.map (λ { (z , p) → z , cong (Sphere.value 9) p
        ∙ Read.pointed 9 (Iso.inv adj-iso g) ∙ cong ST.∣_∣₂ (Iso.sec adj-iso g) })
        (lift-loops (fst (Iso.inv adj-iso g)))

    lift : (y : S₊ 10 → X₁₀) → fst Descent.sixfold (Sphere.value 9 (proj ∘ y))
      ≡ ST.∣ up 6 (adj proj) ∘ up 7 y , refl ∣₂
    lift = lift-along proj

    onto : isSurjective readout
    onto = surjective conn represent
