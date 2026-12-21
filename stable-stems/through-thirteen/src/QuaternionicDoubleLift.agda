{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicDoubleLift where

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

open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.JamesReading using (module M)
open import StemSeven.FourthStem using (q)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (quaternionic)
import QuaternionicImage
import StemSeven.EtaPre as Pre

-- In π₁₀(S⁴) doubles come from two sources: suspension from S³
-- and precomposites of the fibre projection in dimension seven.
A = π'Gr 9 (S₊∙ 4)
B = π'Gr 6 (S₊∙ 4)
E = suspMapπ'Hom {A = S₊∙ 3} 8
E₀ = suspMapπ'Hom {A = S₊∙ 3} 5
E₄ = suspMapπ'Hom {A = S₊∙ 4} 6
Q = ∣ q ∣₂
module U = GroupStr (snd A)
module V = GroupStr (snd B)
private
  module R = M.InDegree 6
  m = M.Q.A→B 6
  module Z = GroupStr (snd (π'Gr 7 (S₊∙ 5)))

  abstract
    diff : T.∥ Σ[ v ∈ π' 7 M.Q.fib ] Σ[ d ∈ π' 6 (S₊∙ 3) ]
      (fst (M.Q.fib→A 6) v V.· fst E₀ d) ≡ pos 2 ℤ[ B ]· Q ∥₁
    diff = T.rec T.squash₁ (λ { (d , t) →
      let b = pos 2 ℤ[ B ]· Q
          a = fst E₀ d
          y = b V.· V.inv a
          e = fst (R.equiv (3 , refl))
          p : isInKer E₄ y
          p = pres· (snd E₄) b (V.inv a) ∙ cong₂ Z._·_
            (homPresℤ· E₄ Q (pos 2) ∙ sym t) (presinv (snd E₄) a) ∙ Z.·InvR _
          r : isInKer m y
          r = sym (retEq e (fst m y)) ∙ cong (invEq e)
            (R.realize-bottom y ∙ p ∙ sym (pres1 (snd R.realize))) ∙ retEq e _
      in T.map (λ { (v , s) → v , d , cong (V._· a) s ∙ sym (V.·Assoc _ _ _)
        ∙ cong (b V.·_) (V.·InvL a) ∙ V.·IdR b }) (M.Q.Ker-A→B⊂Im-fib→A 6 y r) })
      QuaternionicImage.twice

module Test {X : Pointed₀} (p : X →∙ S₊∙ 4)
    (low : (x : π' 9 (S₊∙ 3)) → isInIm (π'∘∙Hom 9 p) (fst E x))
    (high : (x : π' 7 M.Q.fib) → isInIm (π'∘∙Hom 6 p) (fst (M.Q.fib→A 6) x)) where
  private
    h = π'∘∙Hom 9 p
    post = π'∘∙Hom 9 q
    module W = GroupStr (snd (π'Gr 9 X))
    abstract
      combine : {a b : fst A} → isInIm h a → isInIm h b → isInIm h (a U.· b)
      combine = T.rec2 T.squash₁ λ { (x , r) (y , s) →
        T.∣ x W.· y , pres· (snd h) x y ∙ cong₂ U._·_ r s ∣₁ }

      along : (g : S₊∙ 9 →∙ S₊∙ 6) (d : π' 6 (S₊∙ 3)) →
        isInIm h (fst (Pre.With.At.by g (S₊∙ 4)) (fst E₀ d))
      along g = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        subst (isInIm h) (cong ∣_∣₂ (suspend-composite-at 5 8 f g)) (low ∣ f ∘∙ g ∣₂)

      first : (g : S₊∙ 9 →∙ S₊∙ 6) → isInIm h (pos 2 ℤ[ A ]· fst post ∣ suspMap 8 g ∣₂)
      first g = T.rec T.squash₁ (λ { (v , d , s) →
        let k = Pre.With.At.by g (S₊∙ 4)
        in subst (isInIm h) (sym (pres· (snd k) _ _) ∙ cong (fst k) s ∙ homPresℤ· k Q (pos 2))
          (combine (T.map (λ { (x , t) → fst (Pre.With.At.by g X) x ,
            Pre.With.commute g p x ∙ cong (fst k) t }) (high v)) (along g d)) }) diff

      top : (b : π' 10 (S₊∙ 7)) → isInIm h (pos 2 ℤ[ A ]· fst post b)
      top = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        T.rec T.squash₁ (λ { (g , r) → subst (λ u → isInIm h (pos 2 ℤ[ A ]· fst post ∣ u ∣₂))
          r (first g) }) (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 8 5) f)

  abstract
    doubles : (x : fst A) → isInIm h (pos 2 ℤ[ A ]· x)
    doubles x = let e = fst (quaternionic 8)
                    (b , d) = invEq e x
      in subst (isInIm h) (homPresℤ· (GroupEquiv→GroupHom (quaternionic 8)) (b , d) (pos 2)
        ∙ cong (pos 2 ℤ[ A ]·_) (secEq e x))
        (combine (subst (isInIm h) (sym (homPresℤ· post b (pos 2))) (top b))
          (low (pos 2 ℤ[ π'Gr 8 (S₊∙ 3) ]· d)))
