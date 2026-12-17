{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimFifteen where

-- The bottom S⁴ → J₂(S⁴) has kernel and cokernel killed by eight
-- on π₁₅. The kernel uses the new bound on the rim quotient. For
-- the cokernel we use the top coordinate of the Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (pos; abs)
open import Cubical.Data.Nat using (ℕ; suc; snotz; _·_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedId)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.TorsionTransfer using (eight; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent)
open import RimSphere using (Q; module M)
open import RimInjection using (b)
open import QuaternionicDegree using (degree-two)
import QuaternionicAxes as Axis
import QuaternionicRim as Lift
import RimAxis
import RimAxisNext
import RimWhitehead
import FibreConeExcision as Excision
import OddFourthReduction
open OddFourthReduction.Coordinates using (top)
import StemSeven.JamesReading as J
import SevenAlgebra

G = π'Gr 14 (S₊∙ 4)
H = π'Gr 14 J.stage
enter : GroupHom G H
enter = π'∘∙Hom 14 b

private
  open IsGroupHom
  U = π'Gr 14 M.Q.fib
  V = π'Gr 13 M.Q.fib
  i = M.Q.A→B 14
  p = M.Q.fib→A 14
  q = M.Q.fib→A 13
  δ = M.Q.B→fib 13
  change : GroupHom H (π'Gr 14 M.stage)
  change = π'∘∙Hom 14 J.identity

  module E = Excision.Attachment 14 7 9 refl (sphereConnected 7) M.rim M.rim-connected
  module F = Excision.Attachment 13 7 8 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 9 1 _ M.rim-connected)

  module Old (v : Lift.Lift) where
    module A = Lift.At v
    module Bound = RimAxis.Model (fst A.σ)
      (λ r → snotz (sym (degree-two v) ∙ cong abs r))
      A.map A.map-connected Axis.y-connected

  abstract
    exponent : Exponent 2 (π'Gr 13 Q)
    exponent x = T.rec (ST.squash₂ _ _) (λ v → Old.Bound.bound v x) Lift.exists

    via : (x : fst G) → fst i x ≡ fst change (fst enter x)
    via = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (cong (_∘∙ u) (ΣPathP (refl , lUnit (snd M.bottom)))
        ∙ ∘∙-assoc J.identity b u)

    fibre : Exponent 8 U
    fibre x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply U x 2 4 ∙ cong (pos 2 ℤ[ U ]·_) (sym t)
      ∙ sym (homPresℤ· r v (pos 2)) ∙ cong (fst r) (SevenAlgebra.source v) ∙ pres1 (snd r) })
      (E.kernel _ (homPresℤ· (π'∘∙Hom 14 E.j) x (pos 4) ∙ RimAxisNext.exponent _))
      where
      r : GroupHom (π'Gr 14 (S₊∙ 7)) U
      r = π'∘∙Hom 14 M.rim

    boundary : (x : fst V) → isInKer q x → pos 8 ℤ[ V ]· x ≡ 1π' 14
    boundary x h = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply V x 4 2 ∙ cong (pos 4 ℤ[ V ]·_) (sym t)
      ∙ sym (homPresℤ· r v (pos 4)) ∙ cong (fst r)
        (RimWhitehead.kernel v (cong (fst top)
          (sym (RimWhitehead.compare v) ∙ cong (fst q) t ∙ homPresℤ· q x (pos 2)
          ∙ cong (pos 2 ℤ[ π'Gr 13 (S₊∙ 4) ]·_) h ∙ rUnitℤ· (π'Gr 13 (S₊∙ 4)) (pos 2))
          ∙ pres1 (snd top))) ∙ pres1 (snd r) })
      (F.kernel _ (homPresℤ· (π'∘∙Hom 13 F.j) x (pos 2) ∙ exponent _))
      where
      r : GroupHom (π'Gr 13 (S₊∙ 7)) V
      r = π'∘∙Hom 13 M.rim

abstract
  kernel : (x : fst G) → isInKer enter x → pos 8 ℤ[ G ]· x ≡ 1π' 15
  kernel x h = T.rec (ST.squash₂ _ _) (λ { (v , t) →
    cong (pos 8 ℤ[ G ]·_) (sym t) ∙ sym (homPresℤ· p v (pos 8))
      ∙ cong (fst p) (fibre v) ∙ pres1 (snd p) })
    (M.Q.Ker-A→B⊂Im-fib→A 14 x (via x ∙ cong (fst change) h ∙ pres1 (snd change)))

  cover : (y : fst H) → isInIm enter (pos 8 ℤ[ H ]· y)
  cover y = T.map (λ { (x , t) → x ,
    isInjective→isMono change (post-injective 14 J.identity isConnectedId)
      {x = fst enter x} {y = pos 8 ℤ[ H ]· y} (sym (via x) ∙ t ∙ sym (homPresℤ· change y (pos 8))) })
    (M.Q.Ker-B→fib⊂Im-A→B 13 (pos 8 ℤ[ π'Gr 14 M.stage ]· fst change y) (homPresℤ· δ (fst change y) (pos 8)
      ∙ boundary _ (M.Q.Im-B→fib⊂Ker-fib→A 13 _ T.∣ fst change y , refl ∣₁)))

module Odd (r : ℕ) where
  module Torsion = At (π'-comm 13 {A = S₊∙ 4}) (π'-comm 13 {A = J.stage}) enter (suc (2 · r))
  module Detect = Torsion.Kernel 8 (eight r) kernel
  module Equivalence = Detect.Cover 8 (eight r) cover
