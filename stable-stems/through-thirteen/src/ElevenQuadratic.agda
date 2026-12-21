{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenQuadratic where

-- A concrete quadratic counterpart of ElevenAttaching.Null. Only a
-- nullhomotopy in S⁴ is required. The coextension is an actual map
-- of spheres and all choices of the James map give the same reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Parity using (double)
open import StemSeven.Projection using (G)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (module Adj)
open import FiveCoextensionSquare using (module W)
open import FiveFibre using (James; Agreement)
open import BinaryJamesFour using (H)
open import EleventhDescent using (A)
open import ElevenJamesResidue using (Quadratic; detects-two)
open import OctonionicInvolution using (a; twice; stable)
import FiveCoextensionCell
import FiveJames
import StemSeven.JamesReading as J
import QuaternionicInvolution
import ElevenAttaching
import ElevenJamesResidue
open ST using (∣_∣₂)

Null : Type₀
Null = W.w ∘∙ a ≡ const∙ _ _

opaque
  inhabited : T.∥ Null ∥₁
  inhabited = Iso.fun ST.PathIdTrunc₀Iso (QuaternionicInvolution.vanishes ∣ a ∣₂ twice)

module With (p : Null) where
  private
    module C = FiveCoextensionCell.Along.Fill a p
    module L = Adj (S₊∙ 4) 14
    module R = Adj (S₊∙ 8) 14
    module V = GroupStr (snd G)
    u = J.read-word ∘∙ C.lift
    σ = toSuspPointed (S₊∙ 8)

  representative : S₊∙ 16 →∙ S₊∙ 5
  representative = Iso.fun (botᵣIso {A = S₊∙ 4} 15) u

  x : fst A
  x = ∣ representative ∣₂

  opaque
    read : (h : James) → Agreement h → fst (H h) x ≡ fst double ∣ a ∣₂
    read h t = cong (fst R.up) (cong (fst (π'∘∙Hom 14 h)) (Iso.ret (fst L.adj) ∣ u ∣₂)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc h J.read-word C.lift) ∙ cong (_∘∙ C.lift) t
         ∙ ∘∙-assoc σ J.collapse C.lift ∙ cong (σ ∘∙_) C.projection))
      ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ 8} 14 (suspMap 13 a)))

    detects : (h : James) → Agreement h → ¬ isInKer (H h) (pos 63 ℤ[ A ]· x)
    detects h t q = stable (sym (homPresℤ· (H h) x (pos 63)
      ∙ cong (pos 63 ℤ[ G ]·_) (read h t)
      ∙ sym (V.·IdR _) ∙ snd (inverse 2 63 1 31 refl) G (fst double ∣ a ∣₂)
        (send {n = 2} double ∣ a ∣₂ twice)) ∙ q)

    test : Quadratic x
    test = T.map (λ { (h , t) → h , t , detects h t }) FiveJames.extension

    full-order-at-two : ¬ Period 252 A x
    full-order-at-two = detects-two x test

  module Together (r : ElevenAttaching.Null) =
    ElevenJamesResidue.With x (ElevenAttaching.With.x r) test (ElevenAttaching.With.spans r)
