{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelvePrimitive where

-- The ν*-bracket on S¹² has odd James value. If it were even,
-- subtract a double to put it in im E₁₁. Its suspension would
-- have order dividing four, contradicting the selected S¹¹
-- class of order eight after the comparison of brackets.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

private module HopfDivisibility where
  -- For a surjection H, test divisibility of H u using a second
  -- homomorphism E. If E(ker H) has exponent dividing m and E(G)
  -- has exponent dividing m·k, any k-divisible H u forces mE u = 0.
  open import Cubical.Data.Nat.Base using (ℕ; _·_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (Period)
  open IsGroupHom

  module Test {G B Z : Group₀} (d : Comm B) (H : GroupHom G Z) (E : GroupHom G B)
      (onto : isSurjective H) (m k : ℕ)
      (kernel : (v : fst G) → isInKer H v → Period m B (fst E v))
      (bound : (v : fst G) → Period (m · k) B (fst E v)) where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd B)
      module W = GroupStr (snd Z)
      M = Torsion.scale B d m
      a = compGroupHom E M

      abstract
        correct : (u t : fst G) → fst H (pos k ℤ[ G ]· t) ≡ fst H u → Period m B (fst E u)
        correct u t h =
          let z = pos k ℤ[ G ]· t
              p = kernel (u A.· A.inv z) (pres· (snd H) u _ ∙ cong (fst H u W.·_)
                (presinv (snd H) z ∙ cong W.inv h) ∙ W.·InvR _)
              q = cong (fst M) (homPresℤ· E t (pos k)) ∙ sym (multiply B (fst E t) m k) ∙ bound t
          in sym (V.·IdR _) ∙ cong (fst a u V.·_)
              (sym (presinv (snd a) z ∙ cong V.inv q ∙ sym (V.·IdL _) ∙ V.·InvR _))
            ∙ sym (pres· (snd a) u _) ∙ p

    abstract
      read : (u : fst G) (v : fst Z) → pos k ℤ[ Z ]· v ≡ fst H u → Period m B (fst E u)
      read u v q = T.rec (V.is-set _ _) (λ { (t , p) → correct u t
        (homPresℤ· H t (pos k) ∙ cong (pos k ℤ[ Z ]·_) p ∙ q) }) (onto v)

open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (module Torsion)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.Empty as Empty
import CyclicKernelAdjustment

open import ThreeByThree using (send; Period)
open import EighteenBinaryBounds using (A; c)
open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₁; E₁₂; H₁₂; module C; module J)
open import EighteenTwelveEta using (double)
open import EighteenTwelveJoint using (joint; m; zero; cases)
open import EighteenTenBound using (onto)
open import EighteenElevenMono using (injective)
open import EighteenElevenFourth using (from-ten)
open import EighteenElevenIndeterminacy using (triple)
open import EighteenElevenSelection using (generator; long)
open import EighteenElevenXi using (compare)
open import EighteenTwelveNormalize using (module B; value)
import EighteenRimIntegral as Rim
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

private
  module Y = GroupStr (snd A₁₃)
  g = pos 2 ℤ[ A 11 ]· generator
  M = Torsion.scale A₁₃ (c 13) 4

  abstract
    short : (v : fst (A 11)) → Period 4 A₁₃ (fst double v)
    short v = T.rec (Y.is-set _ _) (λ { (t , p) →
      multiply A₁₃ (fst double v) 2 2 ∙ cong (pos 2 ℤ[ A₁₃ ]·_)
        (sym (homPresℤ· double v (pos 2)) ∙ cong (fst double) (sym p))
        ∙ triple t }) (from-ten v)

    live : ¬ isInKer double g
    live p = snd long (injective _ (cong (fst E₁₁) (multiply (A 11) generator 2 2)
      ∙ homPresℤ· E₁₁ g (pos 2) ∙ joint _ p (J.suspends g)))

    kernel : (u : fst A₁₂) → isInKer H₁₂ u → Period 4 A₁₃ (fst E₁₂ u)
    kernel u h = T.rec (Y.is-set _ _) (λ { (v , t) →
      subst (λ z → Period 4 A₁₃ (fst E₁₂ z)) t (short v) }) (J.exact u h)

  module Test = HopfDivisibility.Test (c 13) H₁₂ E₁₂ onto 4 2 kernel (λ v → Rim.eight (fst E₁₂ v))
    using (read)

  abstract
    even : (u : fst A₁₂) → Period 120 J.Z (fst H₁₂ u) → Period 4 A₁₃ (fst E₁₂ u)
    even u p = let v , q = C.divide 119 2 refl (fst H₁₂ u) p in Test.read u v q

    detect : (v : fst A₁₂) → B.Member v → ¬ Period 120 J.Z (fst H₁₂ v)
    detect v h p = live (compare v h ∙ send {n = 4} (Torsion.scale A₁₃ (c 13) 189) _
      (presinv (snd M) (fst E₁₂ v) ∙ cong Y.inv (even v p) ∙ sym (Y.·IdL _) ∙ Y.·InvR _))

abstract
  double-period : (v : fst (A 11)) → Period 4 A₁₃ (fst double v)
  double-period = short

gamma : fst A₁₂
gamma = pos 15 ℤ[ A₁₂ ]· fst value

abstract
  length : Period 16 J.Z (fst H₁₂ gamma)
  length = cong (pos 16 ℤ[ J.Z ]·_) (homPresℤ· H₁₂ (fst value) (pos 15))
    ∙ sym (multiply J.Z (fst H₁₂ (fst value)) 16 15) ∙ C.period _

  large : ¬ Period 8 J.Z (fst H₁₂ gamma)
  large h = detect (fst value) (snd value) (multiply J.Z (fst H₁₂ (fst value)) 8 15
    ∙ cong (pos 8 ℤ[ J.Z ]·_) (sym (homPresℤ· H₁₂ (fst value) (pos 15))) ∙ h)

private
  abstract
    odd : (y : fst A₁₃) (n : ℕ) → pos (suc (n · 2)) ℤ[ A₁₃ ]· fst M y ≡ fst M y
    odd y n = cong (fst M y Y.·_) (multiply A₁₃ (fst M y) n 2
      ∙ cong (pos n ℤ[ A₁₃ ]·_) (sym (multiply A₁₃ y 2 4) ∙ Rim.eight y)
      ∙ pres1 (snd (Torsion.scale A₁₃ (c 13) n))) ∙ Y.·IdR _

    negative : (y : fst A₁₃) → fst M (Y.inv y) ≡ fst M y
    negative y = presinv (snd M) y ∙ sym (GroupTheory.invUniqueR A₁₃ {fst M y} {fst M y}
      (sym (cong (fst M y Y.·_) (Y.·IdR _)) ∙ sym (multiply A₁₃ y 2 4) ∙ Rim.eight y))

abstract
  link : fst double (pos 2 ℤ[ A 11 ]· generator) ≡ pos 4 ℤ[ A₁₃ ]· (fst E₁₂ gamma)
  link = let y = fst E₁₂ (fst value) in compare (fst value) (snd value)
    ∙ homPresℤ· M (Y.inv y) (pos 189) ∙ odd (Y.inv y) 94 ∙ negative y
    ∙ sym (odd y 7) ∙ sym (homPresℤ· M y (pos 15))
    ∙ cong (fst M) (sym (homPresℤ· E₁₂ (fst value) (pos 15)))

  image-long : ¬ Period 4 A₁₃ (fst E₁₂ gamma)
  image-long p = live (link ∙ p)

module Axis = CyclicKernelAdjustment.At (c 12) E₁₂ H₁₂ joint m zero cases gamma
  (Rim.eight (fst E₁₂ gamma)) length large
open Axis public using (order; exact)

abstract
  midpoint : fst E₁₁ (pos 4 ℤ[ A 11 ]· generator) ≡ pos 16 ℤ[ A₁₂ ]· gamma
  midpoint =
    let w = pos 4 ℤ[ A 11 ]· generator
        u = fst E₁₁ w
        p = send {n = 2} E₁₁ w (sym (multiply (A 11) generator 2 4) ∙ fst long)
        q = homPresℤ· double generator (pos 4) ∙ short generator
    in T.rec (GroupStr.is-set (snd A₁₂) _ _)
      (Sum.rec (λ t → Empty.rec (snd long (injective w t))) (λ t → t ∙ sym Axis.midpoint))
      (cases u q p)
