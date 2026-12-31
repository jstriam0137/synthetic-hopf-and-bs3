{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenXi where

-- Compare the selected ⟨σ,6ν,σ⟩ with six times the suspension
-- of ⟨σ,ν,σ⟩ on S¹². The factor 126 kills the two ambiguity
-- groups already on the eleventh sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import SuspensionComposition using (raise; iterate; module Post)
open import ReadSuspensions using (on-map)
open import ThreeByThree using (send; Period)
open import DyadicScale using (doubles)
open import EighteenBinaryBounds using (A; c)
open import EighteenTwelveDouble using (A₁₃; E₁₂)
open import EighteenTwelveEta using (double)
open import EighteenMiddleColumns using (H₁₃; module Twelve)
open import EighteenElevenSelection using (generator; marked)
open import EighteenElevenReading using (before-twice; after-twice)
import EighteenElevenShuffle as S
import StableTodaLift
import TodaCoset
import TodaTailMultiple
import HigherStems.Toda as Br
import HigherStems.TodaNaturality as Natural
import TodaLifting
import ElevenStability
import MarkedNullHopf
import NullHopf
import RightSuspension
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

private
  f = σ 4
  g = ν 15
  h = σ 14
  d = degree 22 6
  test = Torsion.scale A₁₃ (c 13) 126
  module X = GroupStr (snd A₁₃)
  module Y = GroupStr (snd (A 11))
  module B = Br.Bracket (σ 3) (ν 14) (σ 13)
  module C = TodaCoset.For f (g ∘∙ d) h using (module B; module Read; L; R; post; pre)
  module R = RightSuspension.Along 20 27 10 S.h using (by; natural)
  module Raise = StableTodaLift.Raise S.f S.g S.h using (even)
  module Up = StableTodaLift.Raise (σ 3) (ν 14) (σ 13) using (odd)
  module N = TodaTailMultiple.On f g h 6 using (module Q; module Take; scale)
  module L = Natural.SameRightClass f g (h ∘∙ degree 29 6) (d ∘∙ h) using (member)
  module W = TodaLifting.Right f g d h using (member)
  i = ElevenStability.eleven
  j = compGroupEquiv (Stem.step 11 5) (Stem.step 11 6)

  abstract
    base : T.∥ B.Candidate ∥₁
    base = B.from-null-classes MarkedNullHopf.full
      (sym (Post.natural 21 14 11 (ν 7) 7 ∣ σ 6 ∣₂)
       ∙ cong (fst (iterate 21 11 7)) (NullHopf.other-order MarkedNullHopf.full)
       ∙ pres1 (snd (iterate 21 11 7)))

    before₂ : (x : fst S.Q.L) → Period 126 (A 11) (fst R.by x)
    before₂ x = multiply (A 11) (fst R.by x) 63 2
      ∙ cong (pos 63 ℤ[ A 11 ]·_) (sym (doubles (A 11) 1 (fst R.by x))
        ∙ sym (pres· (snd R.by) x x)
        ∙ cong (λ z → ST.map (_∘∙ z) (GroupStr._·_ (snd S.Q.L) x x)) (sym (Pre.With.to-normal S.h)))
      ∙ before-twice x

    before : (x : fst C.L) → isInKer test (fst C.pre x)
    before x = let y = invEq (fst i) x in
      cong (fst test) (sym (R.natural 2 y ∙ cong (fst C.pre) (secEq (fst i) x)))
      ∙ send {n = 126} double (fst R.by y) (before₂ y)

    after₂ : (x : fst S.Q.R) → Period 126 (A 11) (fst S.post x)
    after₂ x = multiply (A 11) (fst S.post x) 63 2
      ∙ cong (pos 63 ℤ[ A 11 ]·_) (sym (doubles (A 11) 1 (fst S.post x))
        ∙ sym (pres· (snd S.post) x x)) ∙ after-twice x

    after : (x : fst C.R) → isInKer test (fst C.post x)
    after x = let y = invEq (fst j) x in
      cong (fst test) (sym (Post.natural 28 17 10 S.f 2 y ∙ cong (fst C.post) (secEq (fst j) x)))
      ∙ send {n = 126} double (fst S.post y) (after₂ y)

    shift : ∣ raise 20 17 2 S.g ∣₂ ≡ ∣ g ∘∙ d ∣₂
    shift =
      let e = iterate 20 17 2 in
      sym (on-map 20 17 2 S.g) ∙ cong (fst e) (source-degree 20 6 (ν 13))
        ∙ homPresℤ· e ∣ ν 13 ∣₂ (pos 6)
        ∙ cong (pos 6 ℤ[ π'Gr 22 (S₊∙ 20) ]·_) (on-map 20 17 2 (ν 13)) ∙ sym (source-degree 22 6 g)

    raised : (x : fst (A 11)) → S.A.Member x → C.B.K.Member (fst double x)
    raised x m = T.rec T.squash₁ (λ u →
      subst (λ z → Br.Bracket.Member f z h (fst double x)) u (Raise.even 1 x m))
      (Iso.fun ST.PathIdTrunc₀Iso shift)

    multiple : (x : fst (A 12)) → B.Member x → C.B.K.Member (pos 6 ℤ[ A₁₃ ]· X.inv (fst E₁₂ x))
    multiple x p =
      let y = X.inv (fst E₁₂ x)
          z = pos 6 ℤ[ A₁₃ ]· y
      in W.member z (L.member (source-degree 29 6 h ∙ sym (target-degree (σ 13) 6))
        z (subst N.Q.B.K.Member (N.scale y) (N.Take.member y (Up.odd 0 x p))))

  module Compare = C.Read test before after using (independent)

abstract
  compare : (v : fst (A 12)) → B.Member v →
    fst double (pos 2 ℤ[ A 11 ]· generator) ≡ pos 4 ℤ[ A₁₃ ]· (pos 189 ℤ[ A₁₃ ]· X.inv (fst E₁₂ v))
  compare v q = T.rec (X.is-set _ _) (λ { (x , m , p) →
    let z = X.inv (fst E₁₂ v) in
      cong (fst double) (cong (pos 2 ℤ[ A 11 ]·_) (sym p) ∙ sym (multiply (A 11) x 2 63))
      ∙ homPresℤ· double x (pos 126)
      ∙ Compare.independent (fst double x , raised x m) (pos 6 ℤ[ A₁₃ ]· z , multiple v q)
      ∙ sym (multiply A₁₃ z 126 6) ∙ multiply A₁₃ z 4 189 }) marked

  half : T.∥ Σ[ u ∈ fst A₁₃ ] (fst double (pos 2 ℤ[ A 11 ]· generator) ≡ pos 4 ℤ[ A₁₃ ]· u) ×
    isInKer H₁₃ u ∥₁
  half = T.map (λ { (v , q) →
    let z = X.inv (fst E₁₂ v) in pos 189 ℤ[ A₁₃ ]· z , compare v q ,
      homPresℤ· H₁₃ z (pos 189) ∙ cong (pos 189 ℤ[ Twelve.Z ]·_)
        (presinv (snd H₁₃) (fst E₁₂ v) ∙ cong (GroupStr.inv (snd Twelve.Z)) (Twelve.suspends v)
          ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g Twelve.Z)
        ∙ rUnitℤ· Twelve.Z (pos 189) }) base
