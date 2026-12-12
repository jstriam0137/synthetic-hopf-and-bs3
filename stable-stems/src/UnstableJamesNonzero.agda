{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableJamesNonzero where

-- A lift of four times a generator in π₁₄(S⁷) cannot have
-- zero top collapse. Otherwise 180 times that generator is zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (·-comm; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; zero-charac-gen)
open import Cubical.Data.Int using (pos; ·Comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import StemSeven.Residues using (reduce)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesCyclicImage using (module Argument)
open import StemSeven.JamesExplicitThree using (degree-three)
open import UnstableJamesPower using (A; B; Z; project; realize; onto)
import StemSeven.JamesTop
import StemSeven.JamesReading as J
import StemSeven.JamesInteger as I
import StemSeven.JamesKernel as K
import StemSeven.JamesResidual as R
import StemSeven.JamesDescent as D

S = π'Gr 13 (S₊∙ 7)
P = π'Gr 10 (S₊∙ 4)

private
  open IsGroupHom
  module U = Argument I.number I.output I.number-zero
  module Q = GroupStr (snd R.C.Q)

  abstract
    triple : (v : fst I.G) → pos 3 ℤ[ R.C.Q ]· fst I.output v ≡ Q.1g
    triple v = T.rec (Q.is-set _ _) (λ { (k , p , h) →
      let m = fst I.number v in
      sym (homPresℤ· I.output v (pos 3))
      ∙ U.transfer (pos 3 ℤ[ I.G ]· v) (m ℤ[ I.G ]· k)
        (homPresℤ· I.number v (pos 3) ∙ sym (ℤ·≡· (pos 3) m)
          ∙ ·Comm (pos 3) m ∙ ℤ·≡· m (pos 3) ∙ cong (m ℤ[ ℤGroup ]·_) (sym p)
          ∙ sym (homPresℤ· I.number k m))
      ∙ homPresℤ· I.output k m
      ∙ cong (m ℤ[ R.C.Q ]·_) (cong (fst R.residual) h ∙ pres1 (snd R.residual))
      ∙ rUnitℤ· R.C.Q m }) degree-three

    period : {G : Group₀} → GroupEquiv (ℤGroup/ 15) G →
      (x : fst G) → pos 15 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
    period {G} e x = let i = invEq (fst e) x in
      cong (pos 15 ℤ[ G ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) i (pos 15))
      ∙ cong (fst (fst e)) (toℕ-injective {k = 15} {fj = pos 15 ℤ[ ℤGroup/ 15 ]· i}
        {fk = (0 , tt)} (reduce 14 i 15 ∙ cong (_mod 15) (·-comm 15 (fst i))
          ∙ zero-charac-gen 15 (fst i))) ∙ pres1 (snd e)

    long : {G : Group₀} (e : GroupEquiv (ℤGroup/ 120) G) →
      ¬ (pos 180 ℤ[ G ]· fst (fst e) (1 , tt) ≡ GroupStr.1g (snd G))
    long {G} e p = snotz (sym (reduce 119 (1 , tt) 180) ∙ cong fst
      (sym (retEq (fst e) (pos 180 ℤ[ ℤGroup/ 120 ]· (1 , tt)))
        ∙ cong (invEq (fst e)) (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 180)
          ∙ p ∙ sym (pres1 (snd e))) ∙ retEq (fst e) (0 , tt)))

    forced : GroupEquiv (ℤGroup/ 15) P →
      (x : fst A) → isInKer project x → pos 45 ℤ[ S ]· fst D.double (fst realize x) ≡ 1π' 14
    forced e x h = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      T.rec (ST.squash₂ _ _) (λ { (y , r) → multiply S _ 15 3
        ∙ cong (pos 15 ℤ[ S ]·_) (sym r)
        ∙ sym (homPresℤ· R.triple y (pos 15)) ∙ cong (fst R.triple) (period e y)
        ∙ pres1 (snd R.triple) })
        (R.C.kernel (pos 3 ℤ[ S ]· fst D.double (fst realize x))
          (homPresℤ· R.C.project _ (pos 3)
          ∙ cong (λ z → pos 3 ℤ[ R.C.Q ]· fst R.residual z)
            (cong (fst realize) (sym p)
            ∙ cong (fst StemSeven.JamesTop.Real.realize) (sym (K.triangle v)))
          ∙ triple v)) }) (J.Q.Ker-A→B⊂Im-fib→A 10 x h)

abstract
  hit : GroupEquiv (ℤGroup/ 15) P → GroupEquiv (ℤGroup/ 120) S →
    T.∥ Σ[ x ∈ fst A ] (¬ isInKer project x) ∥₁
  hit e t = let v = fst (fst t) (1 , tt) in
    T.rec T.squash₁ (λ { (y , p) → T.map (λ { (x , q) → x , λ h →
      long t (multiply S v 45 4 ∙ cong (pos 45 ℤ[ S ]·_)
        (sym (cong (fst D.double) q ∙ p)) ∙ forced e x h) }) (onto y) })
      (D.descend v)
