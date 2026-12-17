{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelveTorsionChart where

-- An injection into C₈ × C₂ × C₉ of exponent dividing twelve
-- factors through C₄ × C₂ × C₃. Any family of 24 distinct classes
-- then exhausts the subgroup.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; iso; isoToIsEquiv; isoFunInjective)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×; prodIso)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ThreeByThree using (Period; send)
open IsGroupHom

Lower = DirProd (DirProd (ℤGroup/ 8) (ℤGroup/ 2)) (ℤGroup/ 9)
Small = DirProd (ℤGroup/ 4) (DirProd (ℤGroup/ 2) (ℤGroup/ 3))
Index = (Fin 2 × Fin 2) × (Fin 2 × Fin 3)

private
  module L = GroupStr (snd Lower)
  module S = GroupStr (snd Small)
  module Even = Generated (ℤGroup/ 8) (2 , tt) 3 refl
  module Triple = Generated (ℤGroup/ 9) (3 , tt) 2 refl

  even : (x : Fin 8) → Period 12 (ℤGroup/ 8) x → Σ[ i ∈ Fin 4 ] Even.map i ≡ x
  even (0 , _) p = (0 , tt) , refl
  even (1 , _) p = Empty.rec (snotz (cong fst p))
  even (2 , _) p = (1 , tt) , refl
  even (3 , _) p = Empty.rec (snotz (cong fst p))
  even (4 , _) p = (2 , tt) , refl
  even (5 , _) p = Empty.rec (snotz (cong fst p))
  even (6 , _) p = (3 , tt) , refl
  even (7 , _) p = Empty.rec (snotz (cong fst p))

  third : (x : Fin 9) → Period 12 (ℤGroup/ 9) x → Σ[ i ∈ Fin 3 ] Triple.map i ≡ x
  third (0 , _) p = (0 , tt) , refl
  third (1 , _) p = Empty.rec (snotz (cong fst p))
  third (2 , _) p = Empty.rec (snotz (cong fst p))
  third (3 , _) p = (1 , tt) , refl
  third (4 , _) p = Empty.rec (snotz (cong fst p))
  third (5 , _) p = Empty.rec (snotz (cong fst p))
  third (6 , _) p = (2 , tt) , refl
  third (7 , _) p = Empty.rec (snotz (cong fst p))
  third (8 , _) p = Empty.rec (snotz (cong fst p))

  include : GroupHom Small Lower
  fst include (a , b , c) = (Even.map a , b) , Triple.map c
  snd include = makeIsGroupHom λ x y → ≡-×
    (≡-× (pres· (snd Even.hom) (fst x) (fst y)) refl)
    (pres· (snd Triple.hom) (snd (snd x)) (snd (snd y)))

  abstract
    lift : (x : fst Lower) → Period 12 Lower x → Σ[ i ∈ fst Small ] fst include i ≡ x
    lift ((a , b) , c) p =
      let u = even a (cong (fst ∘ fst) p)
          v = third c (cong snd p)
      in (fst u , b , fst v) , ≡-× (≡-× (snd u) refl) (snd v)

  paired : Iso (Fin 2 × Fin 3) (Fin 6)
  paired = Iso-Fin×Fin-Fin· {2} {3}

  count : Iso (fst Small) (Fin 24)
  count = compIso (prodIso Cubical.Foundations.Isomorphism.idIso paired) (Iso-Fin×Fin-Fin· {4} {6})

  enumerate : Iso (Fin 24) Index
  enumerate = invIso (compIso (prodIso (Iso-Fin×Fin-Fin· {2} {2}) paired) (Iso-Fin×Fin-Fin· {4} {6}))

module Saturated {G : Group₀} (f : GroupHom G Lower) (mono : isMono f)
    (period : (x : fst G) → Period 12 G x)
    (family : Index → fst G) (distinct : {i j : Index} → family i ≡ family j → i ≡ j) where
  private
    read : fst G → fst Small
    read x = fst (lift (fst f x) (send {n = 12} f x (period x)))

    abstract
      recover : (x : fst G) → fst include (read x) ≡ fst f x
      recover x = snd (lift (fst f x) (send {n = 12} f x (period x)))

      inject : {x y : fst G} → read x ≡ read y → x ≡ y
      inject {x} {y} p = mono (sym (recover x) ∙ cong (fst include) p ∙ recover y)

    list = family ∘ Iso.fun enumerate
    full : Fin 24 ≃ fst Small
    full = (read ∘ list) , finite-equivalence S.is-set
      (isomorphism-bound (invIso count) (fin-bound 24)) (read ∘ list)
      (λ p → isoFunInjective enumerate _ _ (distinct (inject p)))

    write = list ∘ invEq full

    abstract
      section : (x : fst Small) → read (write x) ≡ x
      section = secEq full

      image : (x : fst Small) → fst f (write x) ≡ fst include x
      image x = sym (recover (write x)) ∙ cong (fst include) (section x)

      preserves : (x y : fst Small) → write (x S.· y) ≡ GroupStr._·_ (snd G) (write x) (write y)
      preserves x y = mono (image (x S.· y) ∙ pres· (snd include) x y
        ∙ cong₂ L._·_ (sym (image x)) (sym (image y)) ∙ sym (pres· (snd f) (write x) (write y)))

  abstract
    chart : GroupEquiv Small G
    chart = (write , isoToIsEquiv (iso write read (λ x → inject (section (read x))) section))
      , makeIsGroupHom preserves

-- The first two bits arise by suspension, the third from a lift of
-- the nonzero James class. No splitting of the James map is assumed.
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import CyclicTests using (module Test)

Bits = DirProd (ℤGroup/ 2) (ℤGroup/ 2)

module Count {G : Group₀} (comm : Comm G)
    (e : GroupHom Bits G) (mono : isMono e)
    (h : GroupHom G (ℤGroup/ 2)) (zero : (a : fst Bits) → isInKer h (fst e a))
    (x : fst G) (hit : fst h x ≡ (1 , tt))
    (z : fst G) (three : Period 3 G z) (nz : ¬ (z ≡ GroupStr.1g (snd G))) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd (ℤGroup/ 2))
    module C = Generated G z 2 three
    scale = Torsion.scale G comm 3

    first : ¬ (C.map (1 , tt) ≡ A.1g)
    first p = nz (sym (A.·IdR _) ∙ p)
    module Detect = Test.For 2 (1 , tt) (1 , tt) tt C.hom first first

    odd : (a : Fin 2) → pos 3 ℤ[ ℤGroup/ 2 ]· a ≡ a
    odd (0 , _) = refl
    odd (1 , _) = refl

    read-one : (b : Fin 2) → pos (fst b) ℤ[ ℤGroup/ 2 ]· (1 , tt) ≡ b
    read-one (0 , _) = refl
    read-one (1 , _) = refl

    bottom : fst Bits → Fin 3 → fst G
    bottom a c = fst e a A.· C.map c
    top : Fin 2 → fst G
    top b = pos (fst b) ℤ[ G ]· x

    abstract
      vanishes : isInKer h z
      vanishes = sym (odd (fst h z)) ∙ send {n = 3} h z three

      triple : (a : fst Bits) (c : Fin 3) → fst scale (bottom a c) ≡ fst e a
      triple a c = pres· (snd scale) _ _
        ∙ cong₂ A._·_ (sym (homPresℤ· e a (pos 3)) ∙ cong (fst e) (≡-× (odd (fst a)) (odd (snd a))))
          (sym (homPresℤ· C.hom c (pos 3)) ∙ cong C.map (period c) ∙ pres1 (snd C.hom))
        ∙ A.·IdR _
        where
        period : (c : Fin 3) → Period 3 (ℤGroup/ 3) c
        period (0 , _) = refl
        period (1 , _) = refl
        period (2 , _) = refl

  family : Index → fst G
  family (a , b , c) = bottom a c A.· top b

  abstract
    read : (i : Index) → fst h (family i) ≡ fst (snd i)
    read (a , b , c) = pres· (snd h) _ _
      ∙ cong₂ B._·_ (pres· (snd h) _ _ ∙ cong₂ B._·_ (zero a)
        (homPresℤ· h z (pos (fst c)) ∙ cong (pos (fst c) ℤ[ ℤGroup/ 2 ]·_) vanishes
          ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· (ℤGroup/ 2) (pos (fst c))) ∙ B.·IdR _)
        (homPresℤ· h x (pos (fst b)) ∙ cong (pos (fst b) ℤ[ ℤGroup/ 2 ]·_) hit ∙ read-one b)
      ∙ B.·IdL _

    distinct : {i j : Index} → family i ≡ family j → i ≡ j
    distinct {i@(a , b , c)} {j@(d , t , u)} p = ≡-× r (≡-× q
      (Detect.mono (GroupTheory.·CancelL G (fst e d)
        (cong (λ v → bottom v c) (sym r) ∙ s))))
      where
      q : b ≡ t
      q = sym (read i) ∙ cong (fst h) p ∙ read j
      s : bottom a c ≡ bottom d u
      s = GroupTheory.·CancelR G (top t) (cong (λ v → bottom a c A.· top v) (sym q) ∙ p)
      r : a ≡ d
      r = mono (sym (triple a c) ∙ cong (fst scale) s ∙ triple d u)
