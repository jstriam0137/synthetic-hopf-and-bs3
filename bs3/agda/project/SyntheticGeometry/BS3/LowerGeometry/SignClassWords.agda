{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SignClassWords where

-- The three finite sign characters read the same produced sign class.
-- Their residues are calculated on literal lifts, with the full change
-- of base point retained in every witness.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness as J
import SyntheticGeometry.BS3.LowerGeometry.PulledWordWitness as Pull
import SyntheticGeometry.BS3.LowerGeometry.CyclicCoefficientParameter as Cyclic
import SyntheticGeometry.BS3.LowerGeometry.RelatorWords as Words
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C
import SyntheticGeometry.BS3.Octahedral.AxialCharacters as Axial
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicRelators as Relations
import SyntheticGeometry.BS3.FiniteExtensions.SignRelatorValues as Values

one-word : W.Word → Unit → W.Word
one-word w _ = w
two-words : Bool → W.Word
two-words = Words.axial
choose : ∀ {ℓ} {X : Type ℓ} → X → X → Bool → X
choose = Words.choose

module Lift {ℓ : Level} (Y : Pointed ℓ) (level-Y : isOfHLevel 4 (typ Y))
  (connected : isConnected 3 (typ Y))
  (f : (EM.EM₁ BoolGroup , EM.embase) →∙ Y) where
  private
    e = FromClass.bundle BoolGroup (typ Y) level-Y (f .fst)
    module G = GroupStr (total e .snd)
  module Given (s : total e .fst) (over : proj e .fst s ≡ false)
    (k : Double (f .fst EM.embase)) (square : G._·_ s s ≡ vert e .fst k) where
    private
      v = carry (f .snd) k
      module V = Values.Values (vert e) s k square
        using (binary; axial-e; axial-d; global-e; global-d)
      module Sign = J.Witnesses BoolGroup false true (one-word (W.square W.first)) Y level-Y
        using (witness)
      module Binary = J.Witnesses B.binary-octahedral-group B.a B.c (one-word W.binary) Y level-Y
        using (witness)
      module Axis = J.Witnesses S.Q16 P.axial P.edge-q two-words Y level-Y
        using (witness)
      pair : L.Lifts e false true
      pair = L.lifts s G.1g over (IsGroupHom.pres1 (proj e .snd))

    abstract
      sign : Sign.witness ST.∣ f .fst ∣₂ (λ _ → v)
      sign = PT.∣ f , refl , pair , (λ _ → k , square , refl) ∣₁

    private
      global-lifts : L.Lifts e (C.global-character .fst B.a) (C.global-character .fst B.c)
      global-lifts = pair
      module Global = Pull.Pull C.global-character B.a B.c (one-word W.binary)
        (λ _ → refl) Y level-Y connected f global-lifts (λ _ → sym k) (λ _ → V.binary)
        using (pulled)
    abstract
      global : Binary.witness ST.∣ f .fst ∘ EMP.inducedFun-EM₁ C.global-character ∣₂ (λ _ → sym v)
      global = subst (Binary.witness _) (funExt (λ _ → carry-inverse (f .snd) k)) Global.pulled

    private
      relations : (i : Bool) → W.value S.Q16 P.axial P.edge-q (two-words i)
        ≡ GroupStr.1g (S.Q16 .snd)
      relations true = Relations.Quaternion.reverse
      relations false = Relations.Quaternion.half
      axial-lifts : L.Lifts e (C.axial-character .fst P.axial) (C.axial-character .fst P.edge-q)
      axial-lifts = L.lifts G.1g s (IsGroupHom.pres1 (proj e .snd)) over
      left-values : (i : Bool) → L.has axial-lifts (two-words i) (choose refl k i)
      left-values true = V.axial-e
      left-values false = V.axial-d
      module Left = Pull.Pull C.axial-character P.axial P.edge-q two-words relations
        Y level-Y connected f axial-lifts (choose refl k) left-values using (pulled)
    abstract
      axial : Axis.witness ST.∣ f .fst ∘ EMP.inducedFun-EM₁ C.axial-character ∣₂ (choose refl v)
      axial = subst (Axis.witness _) (funExt λ { true → carry-unit (f .snd) ; false → refl }) Left.pulled

    private
      parity-lifts : L.Lifts e (Axial.global .fst P.axial) (Axial.global .fst P.edge-q)
      parity-lifts = L.lifts s s over over
      right-values : (i : Bool) → L.has parity-lifts (two-words i) (choose k (sym k) i)
      right-values true = V.global-e
      right-values false = V.global-d
      module Right = Pull.Pull Axial.global P.axial P.edge-q two-words relations
        Y level-Y connected f parity-lifts (choose k (sym k)) right-values using (pulled)
    abstract
      parity : Axis.witness ST.∣ f .fst ∘ EMP.inducedFun-EM₁ Axial.global ∣₂ (choose v (sym v))
      parity = subst (Axis.witness _) (funExt λ { true → refl ; false → carry-inverse (f .snd) k }) Right.pulled

module Parameter {ℓ : Level} (Y : Pointed ℓ) (level-Y : isOfHLevel 4 (typ Y))
  (connected : isConnected 3 (typ Y)) (v : Double (pt Y)) where
  private
    module R = Cyclic.Realize Y level-Y v using (pointed; lift-witness)
    module Lifted = Lift Y level-Y connected R.pointed using (module Given)
  pointed : (EM.EM₁ BoolGroup , EM.embase) →∙ Y
  pointed = R.pointed
  private
    e = FromClass.bundle BoolGroup (typ Y) level-Y (pointed .fst)
    LiftData : Type ℓ
    LiftData = Σ[ s ∈ total e .fst ] (proj e .fst s ≡ false) ×
      (Σ[ k ∈ Double (pointed .fst EM.embase) ]
        (GroupStr._·_ (total e .snd) s s ≡ vert e .fst k) × (carry (pointed .snd) k ≡ v))
  sign : J.Witnesses.witness BoolGroup false true (one-word (W.square W.first))
    Y level-Y ST.∣ pointed .fst ∣₂ (λ _ → v)
  sign = PT.rec {A = LiftData} PT.squash₁
    (λ { (s , over , k , square , hit) → subst
      (J.Witnesses.witness BoolGroup false true (one-word (W.square W.first)) Y level-Y ST.∣ pointed .fst ∣₂)
      (funExt (λ _ → hit)) (Lifted.Given.sign s over k square) }) R.lift-witness
  global : J.Witnesses.witness B.binary-octahedral-group B.a B.c (one-word W.binary)
    Y level-Y ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ C.global-character ∣₂ (λ _ → sym v)
  global = PT.rec {A = LiftData} PT.squash₁
    (λ { (s , over , k , square , hit) → subst
      (J.Witnesses.witness B.binary-octahedral-group B.a B.c (one-word W.binary) Y level-Y
        ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ C.global-character ∣₂)
      (funExt (λ _ → cong sym hit)) (Lifted.Given.global s over k square) }) R.lift-witness
  axial : J.Witnesses.witness S.Q16 P.axial P.edge-q two-words Y level-Y
    ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ C.axial-character ∣₂ (choose refl v)
  axial = PT.rec {A = LiftData} PT.squash₁
    (λ { (s , over , k , square , hit) → subst
      (J.Witnesses.witness S.Q16 P.axial P.edge-q two-words Y level-Y
        ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ C.axial-character ∣₂)
      (cong (choose refl) hit)
      (Lifted.Given.axial s over k square) }) R.lift-witness
  parity : J.Witnesses.witness S.Q16 P.axial P.edge-q two-words Y level-Y
    ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ Axial.global ∣₂ (choose v (sym v))
  parity = PT.rec {A = LiftData} PT.squash₁
    (λ { (s , over , k , square , hit) → subst
      (J.Witnesses.witness S.Q16 P.axial P.edge-q two-words Y level-Y
        ST.∣ pointed .fst ∘ EMP.inducedFun-EM₁ Axial.global ∣₂)
      (cong (λ w → choose w (sym w)) hit)
      (Lifted.Given.parity s over k square) }) R.lift-witness
