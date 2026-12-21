{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesBinaryDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open IsGroupHom

open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RimDirection using (F; J₂; i; δ; module Relative)
open import ThreeByThree using (Period)
open import ThirteenCyclicDescent using (module Transfer)
open import ThirteenJames using (Stable)
import ThirteenFive as Five
import CrossProductExtension
import CrossAttachment as C
import JamesCrossLift as L
import JamesPair
import RimColumns
import TwelfthBottom

private
  module Pair = JamesPair.At M.rim M.rim-connected
  module R = Transfer.Along Five.stabilize Five.surjective
  scale = Torsion.scale F (π'-comm 14 {A = M.Q.fib}) 2

abstract
  cross : (h : C.W →∙ M.Q.fib) → Period 2 F (fst (π'∘∙Hom 15 h) Relative.z)
  cross h = CrossProductExtension.Test.kills M.Q.fib L.conn 2 h
    (L.extensions (fst h ∘ P.inl , snd h)
      (fst h ∘ P.inr , cong (fst h) (sym (P.push tt)) ∙ snd h))
    (h ∘∙ (C.attach ∘∙ Iso.fun (pre∘∙equiv Relative.sphere) (idfun∙ (S₊∙ 16)))) refl

  fibre : (v : fst F) → Period 64 F v
  fibre v = T.rec (ST.squash₂ _ _) (λ { (u , sur) → T.rec (ST.squash₂ _ _) (λ { (h , cover) →
    T.rec (ST.squash₂ _ _) (λ { (k , t) →
      multiply F v 2 32 ∙ cong (fst scale) (multiply F v 2 16 ∙ sym t)
      ∙ homPresℤ· scale (fst (π'∘∙Hom 15 h) Relative.z) k ∙ cong (k ℤ[ F ]·_) (cross h)
      ∙ rUnitℤ· F k }) (Relative.At.line h cover v) })
    (Pair.cover 16 RimColumns.mono u sur TwelfthBottom.cofiber) }) RimColumns.generator

  descend : (x : fst J₂) → isInIm i (pos 64 ℤ[ J₂ ]· x)
  descend x = M.Q.Ker-B→fib⊂Im-A→B 15 _
    (homPresℤ· δ x (pos 64) ∙ fibre _)

-- Descent to S⁴ costs only a power of two. We can avoid a further
-- suspension estimate on S³ by using the vanishing of q in Cν.
fourth = compGroupHom i R.r

abstract
  stable : (x : fst Stable) → isInIm fourth (pos 256 ℤ[ Stable ]· x)
  stable x = T.rec T.squash₁ (λ { (u , p) → T.map (λ { (w , t) →
    w , cong (fst R.r) t ∙ homPresℤ· R.r u (pos 64)
      ∙ cong (pos 64 ℤ[ Stable ]·_) p ∙ sym (multiply Stable x 64 4) }) (descend u) })
      (R.lifted x)
