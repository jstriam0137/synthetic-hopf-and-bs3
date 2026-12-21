{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthBoundaryCount where

-- A square of four kernel elements and four distinct values of the
-- boundary account for all sixteen elements of the binary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; idIso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×; prodIso)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isMono; isInIm; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundExhaustion using (exhausts)
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import CyclicTests using (module Test)
open IsGroupHom

Plane = DirProd (ℤGroup/ 2) (ℤGroup/ 2)
Binary = DirProd (ℤGroup/ 8) (ℤGroup/ 2)
private
  module Four = Test 3 (2 , tt) (2 , tt)
  enum : Iso (Fin 16) (Fin 4 × fst Plane)
  enum = invIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2})) (Iso-Fin×Fin-Fin· {4} {4}))

module Count {G Y : Group₀} (c : Comm G) (d : GroupHom G Y)
  (all : (x : fst G) → Period 72 G x)
  (e : GroupEquiv Binary (Torsion.group G c 8))
  (f : GroupHom Plane G) (mono : isMono f)
  (two : (z : fst Plane) → Period 2 G (fst f z))
  (killed : (z : fst Plane) → isInKer d (fst f z))
  (w : fst Y) (four : Period 4 Y w) (live : ¬ Period 2 Y w)
  (v : fst G) (hit : fst d v ≡ w) where
  private
    module X = GroupStr (snd G)
    module D = GroupStr (snd Y)
    module L = Torsion G c 8
    module R = Generated Y w 3 four

    u : fst G
    u = pos 9 ℤ[ G ]· v
    point : Fin 4 → fst G
    point i = pos (fst i) ℤ[ G ]· u
    pair : Fin 4 × fst Plane → fst G
    pair (i , z) = point i X.· fst f z

    abstract
      direct : isMono R.hom
      direct = Four.For.mono tt R.hom live live

      power : Period 8 G u
      power = sym (multiply G v 8 9) ∙ all v

      value : fst d u ≡ w
      value = homPresℤ· d v (pos 9) ∙ cong (pos 9 ℤ[ Y ]·_) hit
        ∙ sym (D.·IdR _) ∙ snd (inverse 4 9 1 2 refl) Y w four

      read : (a : Fin 4 × fst Plane) → fst d (pair a) ≡ fst R.hom (fst a)
      read (i , z) = pres· (snd d) _ _ ∙ cong₂ D._·_
        (homPresℤ· d u (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Y ]·_) value)
        (killed z) ∙ D.·IdR _

      valid : (a : Fin 4 × fst Plane) → Period 8 G (pair a)
      valid (i , z) = pres· (snd L.scale) _ _
        ∙ cong₂ X._·_ (homPresℤ· L.scale u (pos (fst i))
          ∙ cong (pos (fst i) ℤ[ G ]·_) power ∙ rUnitℤ· G _)
          (multiply G (fst f z) 4 2 ∙ cong (pos 4 ℤ[ G ]·_) (two z) ∙ rUnitℤ· G _)
        ∙ X.·IdL _

      distinct : (a b : Fin 4 × fst Plane) → pair a ≡ pair b → a ≡ b
      distinct (i , z) (j , t) p = ≡-× q (mono {z} {t} (GroupTheory.·CancelL G (point i)
        (p ∙ cong (X._· fst f t) (cong point (sym q)))))
        where
        q : i ≡ j
        q = direct {i} {j} (sym (read (i , z)) ∙ cong (fst d) p ∙ read (j , t))

    table : Fin 16 → fst L.group
    table n = let a = Iso.fun enum n in pair a , valid a

    abstract
      cover : (x : fst L.group) → T.∥ Σ[ n ∈ Fin 16 ] table n ≡ x ∥₁
      cover = exhausts (isomorphism-bound
        (compIso (invIso (Iso-Fin×Fin-Fin· {8} {2})) (equivToIso (fst e))) (fin-bound 16))
        table (λ {i} {j} p → isoFunInjective enum i j (distinct _ _ (cong fst p)))

      at-unit : (a : Fin 4 × fst Plane) → isInKer d (pair a) → fst f (snd a) ≡ pair a
      at-unit (i , z) p = sym (cong (X._· fst f z) (cong point
        (direct {i} {(0 , tt)} (sym (read (i , z)) ∙ p))) ∙ X.·IdL _)

  abstract
    complete : (x : fst G) → Period 8 G x → isInKer d x → isInIm f x
    complete x t p = T.map (λ { (n , q) → let a = Iso.fun enum n in
      snd a , at-unit a (cong (fst d) (cong fst q) ∙ p) ∙ cong fst q }) (cover (x , t))
