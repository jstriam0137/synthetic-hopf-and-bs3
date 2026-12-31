{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoStepKernelBases where

-- Independent generators in the two possible extensions of
-- C₄ ⊕ C₄ ⊕ C₂ by a central involution, when the C₂ splits.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (both; period)
open import ChosenCharts using (C; _⊕_)
open import DetectedDyadicAxis using (module Axis; module Full; Faithful)
open IsGroupHom

open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
import Cubical.HITs.PropositionalTruncation as T

Flat = C 2 ⊕ C 4 ⊕ C 4 ⊕ C 2
Long = C 2 ⊕ C 4 ⊕ C 8
private
  e : Fin 64 ≃ fst Flat
  e = compEquiv (invEquiv (factorEquiv {2} {32})) (≃-× (idEquiv _)
    (compEquiv (invEquiv (factorEquiv {4} {8})) (≃-× (idEquiv _)
      (invEquiv (factorEquiv {4} {2})))))

  f : Fin 64 ≃ fst Long
  f = compEquiv (invEquiv (factorEquiv {2} {32})) (≃-× (idEquiv _) (invEquiv (factorEquiv {4} {8})))

  abstract
    flat : (x : fst Flat) → Period 8 Flat x
    flat = both {C 2} {C 4 ⊕ C 4 ⊕ C 2} 8 (period 1 4)
      (both {C 4} {C 4 ⊕ C 2} 8 (period 3 2)
        (both {C 4} {C 2} 8 (period 3 2) (period 1 4)))

    long : (x : fst Long) → Period 8 Long x
    long = both {C 2} {C 4 ⊕ C 8} 8 (period 1 4)
      (both {C 4} {C 8} 8 (period 3 2) (period 7 1))

module At {G B Z : Group₀} (c : Comm G) (E : GroupHom G B) (r : GroupHom B (C 2))
    (w : fst G) (tw : Period 2 G w) (last : ¬ isInKer r (fst E w))
    (m : fst G) (tm : Period 2 G m) (live : ¬ (m ≡ GroupStr.1g (snd G))) (dead : isInKer E m)
    (bound : Bound 64 (fst (Torsion.group G c 8))) where
  private
    module A = GroupStr (snd G)
    d = compGroupHom E r

    abstract
      killed : (y : fst G) → isInKer d (pos 2 ℤ[ G ]· y)
      killed y = homPresℤ· d y (pos 2) ∙ period 1 1 _

      hit : ¬ isInKer d (pos 1 ℤ[ G ]· w)
      hit t = last (cong (fst d) (sym (A.·IdR w)) ∙ t)

  Binary = Torsion.group G c 8
  Choice = GroupEquiv Flat Binary ⊎ GroupEquiv Long Binary

  module Short (p q : GroupHom B Z) (u v : fst G) (tu : Period 4 G u) (tv : Period 4 G v)
     (a : ¬ isInKer p (fst E (pos 2 ℤ[ G ]· u)))
     (b : ¬ isInKer q (fst E (pos 2 ℤ[ G ]· v)))
     (z : isInKer q (fst E (pos 2 ℤ[ G ]· u))) where
    private
      module M = Axis 1 0 refl {G} m tm
      module U = Axis.Add 2 2 refl {G} u tu c M.f
      module V = Axis.Add 2 2 refl {G} v tv c U.sum
      module W = Axis.Add 1 0 refl {G} w tw c V.sum
      i = compGroupHom E p
      j = compGroupHom E q

      abstract
        vanishes : isInKer E (pos 1 ℤ[ G ]· m)
        vanishes = cong (fst E) (A.·IdR m) ∙ dead

        first : Faithful U.sum
        first = U.detect i a (M.invisible i (cong (fst p) vanishes ∙ pres1 (snd p)))
          (M.base (λ t → live (sym (A.·IdR m) ∙ t)))

        second : Faithful V.sum
        second = V.detect j b (U.vanishes j z
          (M.invisible j (cong (fst q) vanishes ∙ pres1 (snd q)))) first

        final : Faithful W.sum
        final = W.detect d hit (V.vanishes d (killed v) (U.vanishes d (killed u)
          (M.invisible d (cong (fst r) vanishes ∙ pres1 (snd r))))) second

    chart : GroupEquiv Flat Binary
    chart = Full.chart c 3 64 e flat W.sum final bound

  module Tall (q : GroupHom B Z) (u v : fst G) (tu : pos 4 ℤ[ G ]· u ≡ m)
     (tv : Period 4 G v) (b : ¬ isInKer q (fst E (pos 2 ℤ[ G ]· v))) where
    private
      module U = Axis 4 6 refl {G} u (multiply G u 2 4 ∙ cong (pos 2 ℤ[ G ]·_) tu ∙ tm)
      module V = Axis.Add 2 2 refl {G} v tv c U.f
      module W = Axis.Add 1 0 refl {G} w tw c V.sum
      j = compGroupHom E q

      abstract
        vanishes : isInKer E (pos 4 ℤ[ G ]· u)
        vanishes = cong (fst E) tu ∙ dead

        second : Faithful V.sum
        second = V.detect j b (U.invisible j (cong (fst q) vanishes ∙ pres1 (snd q)))
          (U.base (λ t → live (sym tu ∙ t)))

        final : Faithful W.sum
        final = W.detect d hit (V.vanishes d (killed v)
          (U.invisible d (cong (fst r) vanishes ∙ pres1 (snd r)))) second

    chart : GroupEquiv Long Binary
    chart = Full.chart c 3 64 f long W.sum final bound

  module Pair (p q : GroupHom B Z) (u v : fst G)
     (a : ¬ isInKer p (fst E (pos 2 ℤ[ G ]· u)))
     (b : ¬ isInKer q (fst E (pos 2 ℤ[ G ]· v)))
     (z : isInKer q (fst E (pos 2 ℤ[ G ]· u))) where
    private
      module O = GroupStr (snd Z)
      scale : GroupHom G G
      scale = Torsion.scale G c 4
      read : GroupHom G Z
      read = compGroupHom (Torsion.scale G c 2) (compGroupHom E q)

      abstract
        cancel : (i : pos 4 ℤ[ G ]· u ≡ m) (j : pos 4 ℤ[ G ]· v ≡ m) → Period 4 G (u A.· v)
        cancel i j = pres· (snd scale) u v ∙ cong₂ A._·_ i j ∙ cong (m A.·_) (sym (A.·IdR m)) ∙ tm

        preserve : ¬ isInKer read (u A.· v)
        preserve h = b (sym (O.·IdL _) ∙ cong (O._· fst read v) (sym z)
          ∙ sym (pres· (snd read) u v) ∙ h)

    choose : (Period 4 G u ⊎ (pos 4 ℤ[ G ]· u ≡ m)) →
      (Period 4 G v ⊎ (pos 4 ℤ[ G ]· v ≡ m)) → Choice
    choose (inl i) (inl j) = inl (Short.chart p q u v i j a b z)
    choose (inl i) (inr j) = inr (Tall.chart p v u j i a)
    choose (inr i) (inl j) = inr (Tall.chart q u v i j b)
    choose (inr i) (inr j) = inr (Tall.chart q u (u A.· v) i (cancel i j) preserve)
module Test {G : Group₀} where
  size : GroupEquiv Flat G ⊎ GroupEquiv Long G → Fin 64 ≃ fst G
  size (inl a) = compEquiv e (fst a)
  size (inr b) = compEquiv f (fst b)

  abstract
    short : GroupEquiv Flat G → (x : fst G) → Period 4 G x
    short a = PeriodCharts.along 4 a (both {C 2} {C 4 ⊕ C 4 ⊕ C 2} 4 (period 1 2)
      (both {C 4} {C 4 ⊕ C 2} 4 (period 3 1)
        (both {C 4} {C 2} 4 (period 3 1) (period 1 2))))
