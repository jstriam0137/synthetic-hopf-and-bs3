{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesThirdCell where

-- The two tests at the third cell use individual classes.  No bound
-- on a group of homotopy classes is part of either test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
import StemSeven.JamesCyclicImage as Cyclic
import StemSeven.JamesTop as T
import StemSeven.JamesBottomCollapse as B
open import StemSeven.JamesInteger
import StemSeven.JamesResidual as R
import StemSeven.JamesReversal as Reverse
import StemSeven.JamesDescent as Descent
import StemSeven.JamesThirdStem as Three
open Three using (Third; AtOne; EtaOnto)
open import StemSeven.JamesFibre using (Map; Chart)

boundary = B.L.B→fib 9
Nonzero = ¬ isInKer boundary u

DegreeThree = PT.∥ Σ[ k ∈ fst G ] (fst number k ≡ pos 3) × isInKer word k ∥₁

private
  open IsGroupHom
  module Reduce {V : Group₀} (h : GroupHom ℤGroup V) (nz : ¬ isInKer h (pos 1))
    (third : isInKer h (pos 3)) where
    module W = GroupStr (snd V)
    kernel : (z : ℤ) → isInKer (modulo 2) z → isInKer h z
    kernel z p = cong (fst h) (sym (snd c) ∙ ℤ·≡· (fst c) (pos 3))
      ∙ homPresℤ· h (pos 3) (fst c)
      ∙ cong (fst c ℤ[ V ]·_) third ∙ rUnitℤ· V (fst c)
      where c = modulo-zero-multiple 2 z p
    module A = Cyclic.Argument (modulo 2) h kernel

    divides : (z : ℤ) → isInKer h z → isInKer (modulo 2) z
    divides z p = check (fst (modulo 2) z) refl
      where
      check : (i : Fin 3) → i ≡ fst (modulo 2) z → isInKer (modulo 2) z
      check (0 , _) eq = sym eq ∙ toℕ-injective {k = 3} refl
      check (1 , _) eq = Empty.rec (nz (A.transfer (pos 1) z (toℕ-injective {k = 3} refl ∙ eq) ∙ p))
      check (2 , _) eq = Empty.rec (nz (sym (GroupTheory.invInv V _)
        ∙ cong W.inv (sym (presinv (snd h) (pos 1))
          ∙ A.transfer (negsuc 0) z (toℕ-injective {k = 3} refl ∙ eq) ∙ p) ∙ GroupTheory.inv1g V))
      check (suc (suc (suc _)) , r) eq = Empty.rec r

  from-deg = GroupEquiv→GroupHom (invGroupEquiv degree)
  δ = compGroupHom from-deg boundary
  module L = GroupStr (snd (π'Gr 9 B.L.fib))
  module A = Cyclic.Argument number output number-zero

  abstract
    off-zero : Nonzero → ¬ isInKer δ (pos 1)
    off-zero nz p = nz (sym (cong (fst boundary)
      (cong (fst from-deg) (sym normalized) ∙ retEq (fst degree) u)) ∙ p)

    in-image : (v : fst G) → isInKer δ (fst number v)
    in-image v = cong (fst boundary) (retEq (fst degree) (fst axis v))
       ∙ B.L.Im-A→B⊂Ker-B→fib 9 _ PT.∣ v , refl ∣₁

    kill : Nonzero → (k : fst G) → fst number k ≡ pos 3 → isInKer word k
      → (v : fst G) → isInKer output v
    kill nz k three p v = A.transfer v (a ℤ[ G ]· k) (sym coord)
       ∙ homPresℤ· output k a ∙ cong (a ℤ[ R.C.Q ]·_)
        (cong (fst R.residual) p ∙ pres1 (snd R.residual)) ∙ rUnitℤ· R.C.Q a
      where
      module Div = Reduce δ (off-zero nz) (cong (fst δ) (sym three) ∙ in-image k)
      residue : isInKer (modulo 2) (fst number v)
      residue = Div.divides _ (in-image v)
      a : ℤ
      a = fst (modulo-zero-multiple 2 (fst number v) residue)
      coord : fst number (a ℤ[ G ]· k) ≡ fst number v
      coord = homPresℤ· number k a ∙ cong (a ℤ[ ℤGroup ]·_) three
        ∙ sym (ℤ·≡· a (pos 3)) ∙ snd (modulo-zero-multiple 2 (fst number v) residue)

abstract
  descent : Nonzero → DegreeThree → T.FibreDescent
  descent nz three = bridge λ v → PT.rec (GroupStr.is-set (snd R.C.Q) _ _)
    (λ { (k , a , p) → kill nz k a p v }) three

  upper : (q : Map) → Chart q → (e : Third) → AtOne q e
    → T.FibreDescent → Bound 15 (π' 10 (S₊∙ 3)) → EtaOnto
    → ImageBound 30 (fst Descent.double)
  upper q s e one down lower onto = R.from-four (Reverse.two e down)
    (R.On.from-three q s lower (λ x → cong (fst (R.On.after-post q))
      (isContr→isProp (Three.On.fourth-stem q s e one onto) x (1π' 11))
        ∙ pres1 (snd (R.On.after-post q))))

  upper-from-cells : (q : Map) → Chart q → (e : Third) → AtOne q e
    → Nonzero → DegreeThree → Bound 15 (π' 10 (S₊∙ 3)) → EtaOnto
    → ImageBound 30 (fst Descent.double)
  upper-from-cells q s e one nz three = upper q s e one (descent nz three)

  bound : (q : Map) → Chart q → (e : Third) → AtOne q e
    → Nonzero → DegreeThree → Bound 15 (π' 10 (S₊∙ 3)) → EtaOnto
    → Bound 120 (π' 14 (S₊∙ 7))
  bound q s e one nz three lower onto =
    Descent.bound (upper-from-cells q s e one nz three lower onto)
