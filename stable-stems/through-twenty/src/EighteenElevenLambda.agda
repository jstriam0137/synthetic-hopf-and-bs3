{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenLambda where

-- A desuspended ν* bracket with nonzero Hopf invariant
-- distinguishes the second generator. Compare after two more
-- suspensions. This avoids a free summand on S¹⁶. The left
-- ambiguity comes from S¹¹ and the right one from S¹⁰.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import SuspensionComposition using (raise; iterate; module Post)
open import ReadSuspensions using (on-map)
open import ThreeByThree using (send; Period)
open import DyadicScale using (doubles)
open import DoubledCone using (module LevelAt)
open import MarkedSixth using (sixth-stem)
open import EighteenBinaryBounds using (A; c)
open import EighteenTwelveDouble using (A₁₃; E₁₂)
open import EighteenTwelveEta using (double)
open import EighteenMiddleColumns using (H₁₃; module Twelve; first; second)
open import EighteenTenFibre using (E₁₀)
open import EighteenElevenReading using (before-twice)
open import EighteenTwelveTransport
open import EighteenElevenSecond using (generator; lower; suspends)
open import EighteenElevenIndeterminacy using (triple)
import EighteenTwelveSelection as S
import EighteenElevenShuffle as Start
import EighteenRimIntegral as Rim
import StableTodaLift
import HigherStems.Toda as Br
import ElevenStability
import FifteenUpperClosed as Fifteen
import RightSuspension
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

middle = σ 7 ∘∙ (-Π (LevelAt.two 21))
module Low = Br.Bracket (ν 8) middle (σ 14)

Marked : Type
Marked = T.∥ Σ[ x ∈ fst A₁₃ ] Low.Member x × (¬ isInKer H₁₃ x) ∥₁

private
  e = compGroupEquiv first second
  step = GroupEquiv→GroupHom e
  test = Torsion.scale X (π'-comm 31 {A = S₊∙ 15}) 2
  t = iterate 28 10 4
  module R = RightSuspension.Along 20 27 10 Start.h using (by; natural)
  i = compGroupEquiv ElevenStability.eleven (Stem.stabilize 11 2)
  module Lifted = StableTodaLift.Raise (ν 8) middle (σ 14) using (even)
  d = iterate 22 15 2
  module Z = GroupStr (snd Twelve.Z)
  module J = GroupStr (snd (π'Gr 22 (S₊∙ 16)))
  module K = GroupStr (snd (π'Gr 24 (S₊∙ 18)))

  abstract
    shift : ∣ raise 22 15 2 middle ∣₂ ≡ ∣ N.a ∣₂
    shift = sym (on-map 22 15 2 middle)
      ∙ cong (fst d) (presinv (snd (π'∘∙Hom 22 (σ 7))) ∣ LevelAt.two 21 ∣₂
        ∙ cong J.inv (cong ∣_∣₂ (LevelAt.double 21 (σ 7))))
      ∙ presinv (snd d) (∣ σ 7 ∣₂ J.· ∣ σ 7 ∣₂)
      ∙ cong K.inv (pres· (snd d) ∣ σ 7 ∣₂ ∣ σ 7 ∣₂
        ∙ cong₂ K._·_ (on-map 22 15 2 (σ 7)) (on-map 22 15 2 (σ 7))
        ∙ cong ∣_∣₂ (sym (LevelAt.double 23 g)))
      ∙ sym (presinv (snd (π'∘∙Hom 24 g)) ∣ LevelAt.two 23 ∣₂)

    multiple : (x : fst A₁₃) → Low.Member x → N.B.Member (pos 126 ℤ[ X ]· fst step x)
    multiple x p = N.send (fst step x) (T.rec T.squash₁ (λ u →
      subst (λ z → Br.Bracket.Member f z h (fst step x)) u (Lifted.even 1 x p))
      (Iso.fun ST.PathIdTrunc₀Iso shift))

    small : (v : fst X) → Period 8 X v
    small v = subst (Period 8 X) (secEq (fst e) v)
      (send {n = 8} step _ (Rim.eight (invEq (fst e) v)))

    reduce : (v : fst X) → Period 126 X v → Period 2 X v
    reduce v p = sym (G.·IdR _) ∙ cong (pos 2 ℤ[ X ]· v G.·_) (sym p)
      ∙ sym (distrℤ· X v (pos 2) (pos 126))
      ∙ multiply X v 16 8 ∙ cong (pos 16 ℤ[ X ]·_) (small v) ∙ rUnitℤ· X (pos 16)

    earlier : (x : fst Start.Q.L) → Period 126 (A 11) (fst R.by x)
    earlier x = multiply (A 11) (fst R.by x) 63 2
      ∙ cong (pos 63 ℤ[ A 11 ]·_) (sym (doubles (A 11) 1 (fst R.by x))
        ∙ sym (pres· (snd R.by) x x)
        ∙ cong (λ z → ST.map (_∘∙ z) (GroupStr._·_ (snd Start.Q.L) x x)) (sym (Pre.With.to-normal Start.h)))
      ∙ before-twice x

    before : (x : fst C.L) → isInKer test (fst C.pre x)
    before x = let y = invEq (fst i) x in
      cong (fst test) (sym (R.natural 4 y ∙ cong (fst C.pre) (secEq (fst i) x)))
      ∙ reduce _ (send {n = 126} t (fst R.by y) (earlier y))

    after : (x : fst C.R) → isInKer test (fst C.post x)
    after x =
      let u = invEq (fst (Stem.step 15 0)) x
      in T.rec (G.is-set _ _) (λ { (v , q) →
        let p = cong (fst (fst (Stem.step 15 0))) q ∙ secEq (fst (Stem.step 15 0)) x
            z = fst (π'∘∙Hom 27 (ν 5)) v
        in cong (fst test) (sym (Post.natural 27 12 9 (ν 5) 5 v ∙ cong (fst C.post) p))
          ∙ send {n = 2} step (fst double (fst E₁₀ z)) (triple z) }) (Fifteen.surjects u)

  module Compare = C.Read test before after using (independent)

  abstract
    detect : (x : fst A₁₃) → ¬ isInKer H₁₃ x → ¬ isInKer H₁₃ (pos 63 ℤ[ A₁₃ ]· x)
    detect x nz q =
      let y = fst H₁₃ x in nz (sym (Z.·IdR _) ∙ cong (y Z.·_) (sym q)
        ∙ cong (y Z.·_) (homPresℤ· H₁₃ x (pos 63)) ∙ multiply Twelve.Z y 32 2
        ∙ cong (pos 32 ℤ[ Twelve.Z ]·_) (Chart.period 1 _ (sixth-stem 15) y)
        ∙ rUnitℤ· Twelve.Z (pos 32))

    power : (x : fst A₁₃) → Low.Member x →
      fst double (pos 2 ℤ[ A 11 ]· generator) ≡ pos 4 ℤ[ A₁₃ ]· (pos 63 ℤ[ A₁₃ ]· x)
    power x p =
      let y = fst double (pos 2 ℤ[ A 11 ]· generator)
          z = pos 4 ℤ[ A₁₃ ]· (pos 63 ℤ[ A₁₃ ]· x)
          a = G.inv (fst up S.generator)
          b = pos 126 ℤ[ X ]· fst step x
      in sym (retEq (fst e) y) ∙ cong (invEq (fst e))
        (homPresℤ· t generator (pos 2)
          ∙ cong (fst test) (presinv (snd t) lower ∙ cong G.inv (cong (fst step) suspends))
          ∙ Compare.independent (a , transport-member S.generator S.member) (b , multiple x p)
          ∙ sym (multiply X (fst step x) 2 126)
          ∙ sym (homPresℤ· step x (pos 252))
          ∙ cong (fst step) (multiply A₁₃ x 4 63)) ∙ retEq (fst e) z

abstract
  half : Marked → T.∥ Σ[ v ∈ fst A₁₃ ] (fst double (pos 2 ℤ[ A 11 ]· generator) ≡ pos 4 ℤ[ A₁₃ ]· v) ×
    (¬ isInKer H₁₃ v) ∥₁
  half = T.map (λ { (x , m , p) → pos 63 ℤ[ A₁₃ ]· x , power x m , detect x p })
