{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthChoices where

-- Each of the four halves of ν₆κ₉ν₂₃ gives a compatible chart.
-- Prescribing the stable image leaves two choices differing by 16P₆ρ₁₃.
-- TwentySixthMarked supplies the selected half.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module BinaryPlaneKernel where
  -- A map out of a marked plane that kills the first vector and
  -- detects the second has the first line as its entire kernel.
  open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import BinaryFlagChart using (Bit; Plane)
  open IsGroupHom

  module Along {G H : Group₀} (f : GroupHom G H) (e : GroupEquiv Plane G)
    (zero : isInKer f (fst (fst e) (fone , fzero)))
    (detect : ¬ isInKer f (fst (fst e) (fzero , fone))) where
    private
      module A = GroupStr (snd Bit)
      module V = GroupStr (snd H)
      h = compGroupHom (GroupEquiv→GroupHom e) f
      abstract
        left : (i : fst Bit) → isInKer h (i , fzero)
        left = ℤ/2-elim {A = λ i → isInKer h (i , fzero)} (pres1 (snd h)) zero

        read : (u : fst Plane) → isInKer h u → snd u ≡ fzero
        read (i , j) p = ℤ/2-elim {A = λ t → isInKer h (fzero , t) → t ≡ fzero}
          (λ _ → refl) (λ q → Empty.rec (detect q)) j
          (sym (V.·IdL _) ∙ cong (V._· fst h (fzero , j)) (sym (left i))
            ∙ sym (pres· (snd h) _ _) ∙ cong (fst h) (≡-× (A.·IdR i) (A.·IdL j)) ∙ p)

      map : Iso (fst Bit) (fst (kerGroup f))
      Iso.fun map i = fst (fst e) (i , fzero) , left i
      Iso.inv map z = fst (invEq (fst e) (fst z))
      Iso.sec map (z , p) = kerGroup≡ f (cong (fst (fst e))
        (≡-× refl (sym (read (invEq (fst e) z) (cong (fst f) (secEq (fst e) z) ∙ p))))
          ∙ secEq (fst e) z)
      Iso.ret map i = cong fst (retEq (fst e) (i , fzero))

    line : fst Bit ≃ fst (kerGroup f)
    line = isoToEquiv map

private module CyclicRootAdjustment where
  -- For a homomorphism to a cyclic group, a root of a class
  -- detected as an involution can be made to agree with any
  -- prescribed root downstairs, by adding the class if necessary.
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_; yes; no; Discrete; EquivPresDiscrete)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (send; Period)
  import CyclicInvolutionMatch as Match
  open IsGroupHom

  module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
    (x : fst G) (p : Period 2 G x) (t : ¬ isInKer f x)
    (n m : ℕ) (size : 2 · m ≡ suc n) (e : GroupEquiv (ℤGroup/ suc n) H) where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd H)
      module R = GroupTheory H
      test : Discrete (fst H)
      test = EquivPresDiscrete (fst e) discreteFin
      b = Torsion.scale G c 2
      j = Torsion.scale H d 2
      abstract
        same : (v : fst H) → Period 2 H v → ¬ (v ≡ V.1g) → v ≡ fst f x
        same v r q = Match.At.unique n e m size v (fst f x) r (send {n = 2} f x p) q t

    abstract
      adjust : (y : fst G) → fst b y ≡ x →
        (s : fst H) → fst j s ≡ fst f x →
        Σ[ z ∈ fst G ] (fst b z ≡ x) × (fst f z ≡ s)
      adjust y h s r with test (s V.· V.inv (fst f y)) V.1g
      ... | yes a = y , h , R.·CancelR (V.inv (fst f y)) (V.·InvR _ ∙ sym a)
      ... | no a = (x A.· y) , (pres· (snd b) x y ∙ cong₂ A._·_ p h ∙ A.·IdL _) ,
        (pres· (snd f) x y ∙ cong (V._· fst f y) (sym (same _ killed a))
          ∙ sym (V.·Assoc _ _ _) ∙ cong (s V.·_) (V.·InvL _) ∙ V.·IdR _)
        where
        killed : Period 2 H (s V.· V.inv (fst f y))
        killed = pres· (snd j) s _ ∙ cong₂ V._·_ r
          (presinv (snd j) _ ∙ cong V.inv (sym (homPresℤ· f y (pos 2)) ∙ cong (fst f) h))
          ∙ V.·InvR _

open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import BinaryFlagChart using (Bit; Plane)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import KappaNuSquare using (X; κν²; nonzero)
open import TwentyIntegral using (merely-cyclic)
open import TwentySixthExact using (A₆; c₆)
open import TwentySixthLine using (vanishing)
open import TwentySixthRise using (up)
open import TwentySixthChart using (long; module L)
open import TwentySixthInvolutions using (chart; rim; first; second)
open import TwentySixthDoubles using (half; exists)
import TwentyFourthSquare as W
import GroupFibreTranslation as F

import IndexedSuspensions as I
open IsGroupHom

double = Torsion.scale A₆ c₆ 2
module All = F.Along double W.six
module Read = All.With up

Choices = All.Fibre
four : Choices → fst Plane ≃ Choices
four v = All.At.labelled v chart

private
  module A = GroupStr (snd A₆)
  module B = GroupStr (snd X)
  comm = π'-comm 64 {A = S₊∙ 46}

  abstract
    zero : isInKer up long
    zero = I.Classes.unpack 65 45 _ _ (split 25 5 1 39 long)
      ∙ cong (fst (iterate 26 6 39)) (vanishing L.generator) ∙ pres1 (snd (iterate 26 6 39))

    kills : isInKer Read.read (fst (fst chart) (fone , fzero))
    kills = cong (fst up) (cong fst first) ∙ homPresℤ· up long (pos 16)
      ∙ cong (pos 16 ℤ[ X ]·_) zero ∙ rUnitℤ· X (pos 16)

    live : ¬ isInKer up W.six
    live p = nonzero (sym W.sixth ∙ p)

    detects : ¬ isInKer Read.read (fst (fst chart) (fzero , fone))
    detects p = live (cong (fst up) (sym (cong fst second)) ∙ p)

  module K = BinaryPlaneKernel.Along Read.read chart kills detects

module Stable (s : fst X) where
  module Q = F.Along Read.pair (W.six , s)
  Lifts = Q.Fibre

  two : Lifts → fst Bit ≃ Lifts
  two v = compEquiv K.line (compEquiv (isoToEquiv Read.joint) (Q.At.translation v))

  abstract
    base : (z : Lifts) → fst (fst (two z) fzero) ≡ fst z
    base z = cong (A._· fst z) (cong fst (pres1 (snd chart))) ∙ A.·IdL _

    other : (z : Lifts) → fst (fst (two z) fone) ≡ rim A.· fst z
    other z = cong (A._· fst z) (cong fst first)

    lifts : pos 2 ℤ[ X ]· s ≡ κν² → T.∥ Lifts ∥₁
    lifts p = T.map2 (λ { (v , t) e →
      let w , a , b = CyclicRootAdjustment.Along.adjust c₆ comm up W.six W.on-six live
            23 12 refl e v t s (p ∙ sym W.sixth)
      in w , ≡-× a b }) exists (merely-cyclic 24)
