{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ClutchSeven where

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

open import SuspensionComposition using (module Along)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import UnstableClient using (nine-three)
import FreeLoopTest
import SuspendedClasses

-- The clutching map takes values in a sevenfold loop space,
-- possibly in a non-neutral component. Seven suspensions carry
-- π₉(S³) of order three into π₁₆(S¹⁰) of order two.
private
  module A = Along 8 2
  B = π'Gr 15 (S₊∙ 10)
  module V = GroupStr (snd B)
  abstract
    zero : (x : fst A.G) → fst (A.E 7) x ≡ 1π' 16
    zero x = let y = fst (A.E 7) x in sym (V.·IdR y)
      ∙ cong (y V.·_) (sym (Chart.period 1 B (sixth-stem 2) y))
      ∙ sym (homPresℤ· (A.E 7) x (pos 3))
      ∙ cong (fst (A.E 7)) (Chart.period 2 A.G nine-three x) ∙ pres1 (snd (A.E 7))

    vanish : (a : S₊∙ 9 →∙ S₊∙ 3) → FreeLoopTest.RaisedNull 7 (fst a)
    vanish a = free (A.ordinary 7 a) (sym (A.computes 7 a) ∙ zero ∣ a ∣₂)

module Sections (Y : S₊ 4 → Pointed₀) (d : S₊∙ 7 →∙ Y north) where
  D : S₊ 4 → Type₀
  D x = S₊∙ 7 →∙ Y x
  total : Pointed₀
  total = Σ (S₊ 4) D , north , d
  p : total →∙ S₊∙ 4
  p = fst , refl
  private
    t : S₊ 3 → D south
    t z = subst D (merid z) d
    module Make (a : S₊∙ 9 →∙ S₊∙ 3) (e : D south) (h : t ∘ fst a ≡ (λ _ → e)) where
      section : (z : S₊ 10) → D (suspFun (fst a) z)
      section north = d
      section south = e
      section (merid z i) = toPathP (funExt⁻ h z) i
      lifted : S₊∙ 10 →∙ total
      lifted = (λ z → suspFun (fst a) z , section z) , refl

  abstract
    lifts : (x : π' 9 (S₊∙ 3)) → isInIm (π'∘∙Hom 9 p)
      (fst (suspMapπ'Hom {A = S₊∙ 3} 8) x)
    lifts = ST.elim (λ _ → isProp→isSet T.squash₁) λ a →
      T.map (λ { (e , h) → ∣ Make.lifted a e h ∣₂ ,
        cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)) ∙ SuspendedClasses.normalize 8 a) })
        (FreeLoopTest.maps {Y = Y south} 7 (ptSn 9) (fst a) t (vanish a))
