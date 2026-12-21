{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicMultiplier where

-- Multiply the attaching class by an integer coprime to three.
-- Its action on the marked three-torsion still detects a generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; +Comm)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π'; -Π; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·; rUnitℤ·ℤ)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StableStems.Vanishing using (fourth-stem)
open import ThirdEndpoints using (module Axis)
open import ThirdStageRaise using (step)
open import ThirdCyclic using (t; H)
open import StemSeven.JamesBoundary using (third-attaching)
open import CubicCoefficient using (multiple; prime-to-three; pair; w)
open import CubicHighNull using (module Paths)
open import CubicCompanions using (α; c)
import StemSeven.EtaPre as Pre
import ThirdPrimitive
import BetaOne as B
open IsGroupHom

S = S₊∙ 11
A = π'Gr 10 S
G = π'Gr 13 S
k = fst multiple
private
  module X = GroupStr (snd G)
  i = idfun∙ S
  signed : ℤ → S →∙ S
  signed (pos n) = degree 10 n
  signed (negsuc 0) = -Π i
  signed (negsuc (suc n)) = ∙Π (-Π i) (signed (negsuc n))

  signed-class : (j : ℤ) → ∣ signed j ∣₂ ≡ j ℤ[ A ]· ∣ i ∣₂
  signed-class (pos n) = sym (pinchMultiple-class 10 n i)
  signed-class (negsuc 0) = refl
  signed-class (negsuc (suc n)) = cong (GroupStr._·_ (snd A) ∣ -Π i ∣₂) (signed-class (negsuc n))

φ = signed k
ψ = φ ∘∙ degree 10 8
d = suspFun∙ (fst (degree 9 4))
δ = suspFun∙ (fst (degree 12 4))
β = (ψ ∘∙ d) ∘∙ α

abstract
  coefficient : ∣ third-attaching ∘∙ ψ ∣₂ ≡ pos 8 ℤ[ H ]· w
  coefficient = cong ∣_∣₂ (sym (∘∙-assoc third-attaching φ (degree 10 8)))
    ∙ source-degree 10 8 (third-attaching ∘∙ φ) ∙ cong (pos 8 ℤ[ H ]·_)
      (cong (fst (π'∘∙Hom 10 third-attaching)) (signed-class k)
        ∙ homPresℤ· (π'∘∙Hom 10 third-attaching) ∣ i ∣₂ k
        ∙ cong (k ℤ[ H ]·_) (cong ∣_∣₂ (∘∙-idˡ third-attaching)) ∙ sym (snd multiple))

private
  pre = Pre.With.At.by c S
  x = ∣ α ∣₂
  pow : GroupHom ℤGroup G
  pow = (_ℤ[ G ]· x) , makeIsGroupHom (distrℤ· G x)

  abstract
    base : fst pre ∣ i ∣₂ ≡ x
    base = cong ∣_∣₂ (cong (i ∘∙_) (sym (Pre.With.to-normal c)) ∙ ∘∙-idʳ α)

    three : pos 3 ℤ[ G ]· x ≡ 1π' 14
    three = cong (pos 3 ℤ[ G ]·_) (step 5) ∙ B.three 6

    at-one : pos 3 ℤ[ G ]· fst pow (pos 1) ≡ 1π' 14
    at-one = cong (pos 3 ℤ[ G ]·_) (X.·IdR x) ∙ three

  module Detect = ThirdPrimitive.Action +Comm pow (pos 1) at-one
  y = fst pow k

  abstract
    live : ¬ (y ≡ 1π' 14)
    live z = B.nonzero 6 (sym (step 5) ∙ sym (X.·IdR x)
      ∙ Detect.detect k prime-to-three z k (sym (rUnitℤ·ℤ k)))

    killed : pos 3 ℤ[ G ]· y ≡ 1π' 14
    killed = homPresℤ· (Torsion.scale G (π'-comm 12 {A = S}) 3) x k
      ∙ cong (k ℤ[ G ]·_) three ∙ rUnitℤ· G k

    pre-d : (f : S →∙ S) → ∣ (f ∘∙ d) ∘∙ α ∣₂ ≡ pos 4 ℤ[ G ]· fst pre ∣ f ∣₂
    pre-d f = cong ∣_∣₂ (cong ((f ∘∙ d) ∘∙_) (Pre.With.to-normal c))
      ∙ cong (fst pre) (ordinary-source-degree 9 4 f) ∙ homPresℤ· pre ∣ f ∣₂ (pos 4)

    β-class : ∣ β ∣₂ ≡ pos 32 ℤ[ G ]· y
    β-class = pre-d ψ ∙ cong (pos 4 ℤ[ G ]·_)
      (cong (fst pre) (source-degree 10 8 φ) ∙ homPresℤ· pre ∣ φ ∣₂ (pos 8)
        ∙ cong (pos 8 ℤ[ G ]·_) (cong (fst pre) (signed-class k)
          ∙ homPresℤ· pre ∣ i ∣₂ k ∙ cong (k ℤ[ G ]·_) base)) ∙ sym (multiply G y 4 8)

    survives : ¬ (∣ β ∣₂ ≡ 1π' 14)
    survives e = live (sym (snd (inverse 3 32 2 21 refl) G y killed)
      ∙ cong (pos 2 ℤ[ G ]·_) (sym β-class ∙ e) ∙ rUnitℤ· G (pos 2))

    period : pos 3 ℤ[ G ]· ∣ β ∣₂ ≡ 1π' 14
    period = sym (homPresℤ· (π'∘∙Hom 13 (ψ ∘∙ d)) x (pos 3))
      ∙ cong (fst (π'∘∙Hom 13 (ψ ∘∙ d))) three ∙ pres1 (snd (π'∘∙Hom 13 (ψ ∘∙ d)))

  factor = Axis.multiple 6 ∣ β ∣₂ ∣ B.α₁ 6 ∣₂ (period , survives) (B.three 6)

n = fst factor

abstract
  recover : ∥ β ∘∙ degree 13 n ≡ B.α₁ 6 ∥₂
  recover = Paths.choose {n = 13} {Y = S} (fourth-stem 5) (β ∘∙ degree 13 n) (B.α₁ 6)
    (source-degree 13 n β ∙ snd factor)

  swap : ∥ (degree 10 80 ∘∙ d) ∘∙ α ≡ α ∘∙ (degree 13 80 ∘∙ δ) ∥₂
  swap = Paths.choose {n = 13} {Y = S} (fourth-stem 5)
    ((degree 10 80 ∘∙ d) ∘∙ α) (α ∘∙ (degree 13 80 ∘∙ δ))
    (pre-d (degree 10 80) ∙ cong (pos 4 ℤ[ G ]·_)
      (cong (fst pre) (signed-class (pos 80)) ∙ homPresℤ· pre ∣ i ∣₂ (pos 80)
        ∙ cong (pos 80 ℤ[ G ]·_) base)
     ∙ sym (cong ∣_∣₂ (sym (∘∙-assoc α (degree 13 80) δ)) ∙ ordinary-source-degree 12 4 (α ∘∙ degree 13 80)
       ∙ cong (pos 4 ℤ[ G ]·_) (source-degree 13 80 α)))
