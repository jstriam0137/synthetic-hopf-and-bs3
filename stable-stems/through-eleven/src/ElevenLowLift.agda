{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLowLift where

-- Desuspend twice a stable class of order eight through S³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import UnstableClient using (quaternionic)
open import EleventhDescent using (A)
open import ElevenAtTwo using (Stable; stabilize; onto)
import EtaTop
open import ElevenLowExponent using (reaches-four)
import SixthVanish
import ElevenIntegral
open import StemSeven.TorsionTransfer using (inverse)

import ElevenComplete as C
open IsGroupHom

private
  G = π'Gr 13 (S₊∙ 3)
  E₃ = iterate 13 2 1

  abstract
    -- 168 = 8 · 21. Remove the odd factor without
    -- changing a prescribed stable value of period four.
    binary-part : (x : fst G) → Period 8 G (pos 21 ℤ[ G ]· x)
    binary-part x = sym (multiply G x 8 21) ∙ ElevenIntegral.period x

    fixes : (z : fst Stable) → Period 4 Stable z → pos 21 ℤ[ Stable ]· z ≡ z
    fixes z p = sym (GroupStr.·IdR (snd Stable) (pos 21 ℤ[ Stable ]· z)) ∙ snd (inverse 4 21 1 5 refl) Stable z p

source = π'Gr 13 (S₊∙ 3)
suspend = iterate 13 2 10

private
  module Z = GroupStr (snd Stable)
  after = iterate 14 3 9

  abstract
    -- The quaternionic top coordinate dies after stabilization.
    bottom-coordinate : (v : fst (π'Gr 14 (S₊∙ 4))) → Σ[ x ∈ fst G ] fst suspend x ≡ fst after v
    bottom-coordinate v = snd t , sym (Z.·IdL _) ∙ cong (Z._· fst suspend (snd t)) (sym (SixthVanish.killed (fst t)))
      ∙ sym (pres· (snd after) (fst EtaTop.post (fst t)) (fst E₃ (snd t)))
      ∙ cong (fst after) (secEq (fst (quaternionic 13)) v)
      where
      t : fst (π'Gr 14 (S₊∙ 7)) × fst G
      t = invEq (fst (quaternionic 13)) v

    reach : (x : fst A) → isInIm suspend (pos 126 ℤ[ Stable ]· fst stabilize x)
    reach x = T.map (λ { (v , t) → fst (bottom-coordinate v) , snd (bottom-coordinate v)
      ∙ cong (fst stabilize) (t ∙ sym (multiply A x 2 63))
      ∙ homPresℤ· stabilize x (pos 126) }) (reaches-four x)

Lifted : fst Stable → Type₀
Lifted z = Σ[ x ∈ fst source ] (Period 8 source x × (fst suspend x ≡ pos 126 ℤ[ Stable ]· z))

abstract
  lifts : (z : fst Stable) → T.∥ Lifted z ∥₁
  lifts z = T.rec T.squash₁ (λ { (x , p) → T.map
    (λ { (u , q) → (pos 21 ℤ[ G ]· u) , binary-part u ,
      homPresℤ· suspend u (pos 21)
      ∙ cong (pos 21 ℤ[ Stable ]·_) (q ∙ cong (pos 126 ℤ[ Stable ]·_) p)
      ∙ fixes (pos 126 ℤ[ Stable ]· z) (sym (multiply Stable z 4 126) ∙ C.period z) }) (reach x) }) (onto z)

  marked : (d : C.Candidate) (w : C.Root) → T.∥ Lifted (C.generator d w) ∥₁
  marked d w = lifts (C.generator d w)

  twice : (d : C.Candidate) → T.∥ Σ[ x ∈ fst source ] (Period 8 source x ×
    (fst suspend x ≡ pos 2 ℤ[ Stable ]· fst d)) ∥₁
  twice d = T.map (λ { (x , p , q) → x , p , q ∙ sym (multiply Stable (fst d) 126 3)
    ∙ multiply Stable (fst d) 189 2 ∙ sym (GroupStr.·IdR (snd Stable) (pos 189 ℤ[ Stable ]· (pos 2 ℤ[ Stable ]· fst d)))
    ∙ snd (inverse 4 189 1 47 refl) Stable (pos 2 ℤ[ Stable ]· fst d)
      (sym (multiply Stable (fst d) 4 2) ∙ C.Two.eight d) }) (lifts (pos 3 ℤ[ Stable ]· fst d))
