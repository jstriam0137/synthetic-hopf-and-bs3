{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicChi where

-- The two outside squares of the row exhibit the two order-three
-- Toda classes as triples. Changing the seventh-stem map to its
-- inverse is multiplication by two on both kinds of brackets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import SuspensionComposition using (S)
open import VanishingClient using (fourth)
open import TodaRowTest using (post; pre)
open import CubicRowGeometry
open import CubicRow using (Diagram)
import CubicRowConditions
import StemSeven.EtaPre as Pre
import TodaCoset
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import MooreIncidence as M
open ST using (∣_∣₂)
open IsGroupHom

G = Stem.G 11 3
H = Stem.G 11 6
D = Stem.G 14 0

private
  module Calc (J : Group₀) where
    open GroupStr (snd J)
    abstract
      recover : (t x : fst J) → t · (pos 2 ℤ[ J ]· x) ≡ x → t ≡ inv x
      recover t x a = GroupTheory.invUniqueL J (GroupTheory.·CancelR J x
        (sym (·Assoc t x x) ∙ cong (t ·_) (cong (x ·_) (sym (·IdR x))) ∙ a ∙ sym (·IdL x)))

  u = degree 15 2
  v = degree 28 2

module At (w : Diagram) where
  open Diagram w
  module C = Test.Output values
  module N = Test.Conditions (CubicRowConditions.Apply.complete s first last)
  module Left (a : S 22 →∙ S 15) where
    private
      module P = TodaCoset.For a h k using (module Read; L; R; post; pre)
      abstract
        l : (x : fst P.L) → fst P.pre x ≡ 1π' 27
        l = ST.elim (λ _ → ST.isSetPathImplicit) λ b →
          cong (λ z → ∣ b ∘∙ z ∣₂) (sym (Pre.With.to-normal k)) ∙ N.right₁ ∣ b ∣₂
        r : (x : fst P.R) → fst P.post x ≡ 1π' 27
        r x = cong (fst P.post) (isContr→isProp (fourth 17) x _) ∙ pres1 (snd P.post)
    open P.Read idGroupHom l r public using (independent)

  module Right (a : S 28 →∙ S 21) where
    private
      module P = TodaCoset.For g e a using (module Read; L; pre)
      abstract
        l : (x : fst P.L) → fst P.pre x ≡ 1π' 30
        l x = cong (fst P.pre) (isContr→isProp (fourth 13) x _) ∙ pres1 (snd P.pre)
    open P.Read idGroupHom l N.left₂ public using (independent)

  abstract
    double₁ : fst C.new₁ ≡ pos 2 ℤ[ G ]· fst C.old₁
    double₁ = Left.independent L C.new₁ (post u (fst C.old₁) ,
      Variation.SameLeftClass.member (u ∘∙ U) L h k
        (M.Action.scale 14 21 (7 , refl) {2} u (pos 2 , refl , sym (pinchMultiple-class 15 2 (idfun∙ _))) ∣ U ∣₂
          ∙ GroupTheory.invUniqueR (Stem.G 7 7) {g = ∣ U ∣₂} {h = pos 2 ℤ[ Stem.G 7 7 ]· ∣ U ∣₂} first) _
        (Natural.Post.member u U h k _ (snd C.old₁)))
      ∙ M.Action.scale 14 25 (3 , refl) {2} u (pos 2 , refl , sym (pinchMultiple-class 15 2 (idfun∙ _))) (fst C.old₁)

    double₂ : fst C.new₂ ≡ pos 2 ℤ[ H ]· fst C.old₂
    double₂ = Right.independent R C.new₂ (pre v (fst C.old₂) ,
      Natural.SameRightClass.member g e (W ∘∙ v) R
        (source-degree 28 2 W ∙ GroupTheory.invUniqueR (Stem.G 7 13) {g = ∣ W ∣₂} {h = pos 2 ℤ[ Stem.G 7 13 ]· ∣ W ∣₂} last) _
        (Natural.Pre.member g e W v _ (snd C.old₂)))
      ∙ ST.elim {B = λ x → pre v x ≡ pos 2 ℤ[ H ]· x} (λ _ → ST.isSetPathImplicit)
        (ordinary-source-degree 28 2) (fst C.old₂)

    triple₁ : pos 3 ℤ[ G ]· C.X ≡ GroupStr.inv (snd G) (fst C.old₁)
    triple₁ = sym (M.Action.scale 14 25 (3 , refl) {3} d
      (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _))) C.X)
      ∙ Calc.recover G (post d C.X) (fst C.old₁)
        (cong (GroupStr._·_ (snd G) (post d C.X)) (sym double₁) ∙ C.first)

    triple₂ : pos 3 ℤ[ H ]· C.Y ≡ GroupStr.inv (snd H) (fst C.old₂)
    triple₂ = sym (ST.elim {B = λ x → pre p x ≡ pos 3 ℤ[ H ]· x}
      (λ _ → ST.isSetPathImplicit) (ordinary-source-degree 28 3) C.Y)
      ∙ Calc.recover H (pre p C.Y) (fst C.old₂)
        (cong (GroupStr._·_ (snd H) (pre p C.Y)) (sym double₂) ∙ C.last)
