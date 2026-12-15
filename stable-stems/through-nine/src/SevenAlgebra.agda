{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenAlgebra where

-- A cyclic source mapping onto all k-fold multiples in a group with
-- that cyclic direct factor has kernel killed by k. No cardinality
-- comparison or decidable equality on the target is needed.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; ·-comm; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom; isInKer; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import LoopDetection using (Killed)
import EighthClassification as Eight
import LowClassification as Low

private
  open IsGroupHom
  swap : (G : Group₀) (x : fst G) (i j : ℕ) →
    pos i ℤ[ G ]· (pos j ℤ[ G ]· x) ≡ pos j ℤ[ G ]· (pos i ℤ[ G ]· x)
  swap G x i j = sym (multiply G x i j) ∙ cong (λ k → pos k ℤ[ G ]· x) (·-comm i j)
    ∙ multiply G x j i

module Cyclic (N k : ℕ) (A B C : Group₀) (e : GroupEquiv (ℤGroup/ suc N) A)
  (t : GroupEquiv (DirProd (ℤGroup/ suc N) C) B)
  (d : GroupHom A B) (cover : (y : fst B) → isInIm d (pos k ℤ[ B ]· y)) where
  private
    module G = GroupStr (snd A)
    module D = GroupStr (snd B)
    module P = Chart N A e
    index : fst A → ℕ
    index x = fst (invEq (fst e) x)

    proj : GroupHom (DirProd (ℤGroup/ suc N) C) A
    proj = compGroupHom (fst , makeIsGroupHom (λ _ _ → refl)) (GroupEquiv→GroupHom e)
    r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv t)) proj
    pair : fst (DirProd (ℤGroup/ suc N) C)
    pair = invEq (fst e) P.generator , GroupStr.1g (snd C)
    y = fst (fst t) pair

    hit : fst r y ≡ P.generator
    hit = cong (fst proj) (retEq (fst t) pair) ∙ secEq (fst e) P.generator

    scalar : (x z : fst A) → pos (index x) ℤ[ A ]· z ≡ pos (index z) ℤ[ A ]· x
    scalar x z = cong (pos (index x) ℤ[ A ]·_) (sym (P.generates z))
      ∙ swap A P.generator (index x) (index z)
      ∙ cong (pos (index z) ℤ[ A ]·_) (P.generates x)

  abstract
    kernel : (x : fst A) → isInKer d x → pos k ℤ[ A ]· x ≡ G.1g
    kernel x p = T.rec (G.is-set _ _) (λ { (z , a) →
      cong (pos k ℤ[ A ]·_) (sym (P.generates x)) ∙ swap A P.generator k (index x)
      ∙ cong (pos (index x) ℤ[ A ]·_) (cong (pos k ℤ[ A ]·_) (sym hit)
        ∙ sym (homPresℤ· r y (pos k)) ∙ cong (fst r) (sym a))
      ∙ sym (homPresℤ· r (fst d z) (pos (index x)))
      ∙ cong (fst r) (sym (homPresℤ· d z (pos (index x))) ∙ cong (fst d) (scalar x z)
        ∙ homPresℤ· d x (pos (index z)) ∙ cong (pos (index z) ℤ[ B ]·_) p
        ∙ rUnitℤ· B (pos (index z))) ∙ pres1 (snd r) }) (cover y)

private
  A = π'Gr 15 (S₊∙ 13)
  B = π'Gr 13 (S₊∙ 6)
  G = π'Gr 14 (S₊∙ 7)
  open Eight using (C₂; Cube; fifteen-seven)
  e = fst fifteen-seven

  abstract
    two : Killed 2 C₂
    two = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ GroupStr.1g (snd C₂)} refl refl

    cube : Killed 2 Cube
    cube (x , y , z) = ≡-× (two x) (≡-× (two y) (two z))

abstract
  source : Killed 2 G
  source x = cong (pos 2 ℤ[ G ]·_) (sym (secEq e x))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom fifteen-seven) (invEq e x) (pos 2))
    ∙ cong (fst e) (cube (invEq e x)) ∙ pres1 (snd fifteen-seven)

  bound : (d : GroupHom A B) → ((y : fst B) → isInIm d (pos 2 ℤ[ B ]· y))
    → (x : fst A) → isInKer d x → pos 2 ℤ[ A ]· x ≡ 1π' 16
  bound = Cyclic.kernel 23 2 A B C₂ (third-stem 8) Low.fourteen-six
