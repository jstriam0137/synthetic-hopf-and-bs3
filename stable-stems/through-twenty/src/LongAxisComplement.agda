{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LongAxisComplement where

-- An abelian group of order 32 and exponent at most eight, with
-- an order-eight element x and an involution w detected modulo
-- doubles, is the direct sum of C₂, C₈ and C₂.

open import Cubical.Foundations.Prelude
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)

private module IndexTwoComplement where
  -- Split a subgroup of index two when it detects divisibility by two.
  -- An enumeration of the larger group orders the possible coset
  -- representatives. Monicity identifies the double without any choice.
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq; retEq; idEquiv)
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import Cubical.Data.Fin using (Fin; factorEquiv; fzero)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Data.Sigma using (≃-×; ≡-×; Σ≡Prop)
  open import Cubical.Relation.Nullary using (¬_; EquivPresDiscrete)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import SevenSplit using (C₂; module Extend)
  open import DyadicPowers using (module At; dyadic)
  import CosetFamilies
  import FiniteBinaryAxes
  open IsGroupHom

  module Along {G K : Group₀} (c : Comm G) (f : GroupHom K G) (mono : isInjective f)
      (n : ℕ) (more : n < 2 · n) (old : Fin n ≃ fst K)
      (all : Fin (2 · n) ≃ fst G) (bound : Bound (2 · n) (fst G))
      (halve : (u : fst K) (z : fst G) → fst f u ≡ dyadic G 1 z →
        Σ[ v ∈ fst K ] dyadic K 1 v ≡ u) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd K)
      module M = At (Group→AbGroup G c) using (mul)
      module Search = FiniteBinaryAxes.Find (EquivPresDiscrete all discreteFin) n (2 · n) more
        (λ j → fst f (fst old j)) (fst all)
        (λ {u} {v} p → sym (retEq all u) ∙ cong (invEq all) p ∙ retEq all v) using (outside)
      z = fst all (fst Search.outside)
      P = Σ[ u ∈ fst K ] fst f u ≡ dyadic G 1 z
      abstract
        outside : (u : fst K) → ¬ (z ≡ fst f u)
        outside u p = snd Search.outside (invEq old u , cong (fst f) (secEq old u) ∙ sym p)

        twice : P
        twice = T.rec (λ u v → Σ≡Prop (λ _ → A.is-set _ _)
          (isInjective→isMono f mono (snd u ∙ sym (snd v))))
          (λ t → t) (CosetFamilies.Extend.twice-in idGroupHom f z outside n
            (fst old , λ {u} {v} p → sym (retEq old u)
              ∙ cong (invEq old) (isInjective→isMono f mono p) ∙ retEq old v) bound)

      i = fst (halve (fst twice) z (snd twice))
      w = A.inv (fst f i) A.· z

      abstract
        square : dyadic G 1 w ≡ A.1g
        square = pres· (snd (M.mul 1)) (A.inv (fst f i)) z
          ∙ cong₂ A._·_ (presinv (snd (M.mul 1)) (fst f i)
            ∙ cong A.inv (sym (pres· (snd f) i i)
              ∙ cong (fst f) (snd (halve (fst twice) z (snd twice))) ∙ snd twice)) refl ∙ A.·InvL _

        apart : (u : fst K) → ¬ (fst f u A.· w ≡ A.1g)
        apart u p = outside (i B.· B.inv u) (sym (A.·Assoc _ _ _
          ∙ cong (A._· z) (A.·InvR _) ∙ A.·IdL _)
          ∙ cong (fst f i A.·_) (GroupTheory.·CancelL G (fst f u) (p ∙ sym (A.·InvR _))
            ∙ sym (presinv (snd f) u)) ∙ sym (pres· (snd f) _ _))

    module E = Extend K G f c w (cong (w A.·_) (A.·IdR w) ∙ square) using (first; hom)
    private
      abstract
        injective : isInjective E.hom
        injective (k , b) = ℤ/2-elim
          {A = λ u → isInKer E.hom (k , u) → (k , u) ≡ (B.1g , fzero)}
          (λ p → ≡-× (mono k (sym (E.first k) ∙ p)) refl)
          (λ p → Empty.rec (apart k p)) b

      indices = compEquiv (invEquiv (factorEquiv {2} {n}))
        (≃-× (idEquiv _) old)

      transposed : Fin (2 · n) ≃ fst (DirProd K C₂)
      transposed = compEquiv indices (isoToEquiv (iso (λ u → snd u , fst u)
        (λ u → snd u , fst u) (λ _ → refl) (λ _ → refl)))
    chart = FiniteBinaryAxes.Full.chart (2 · n) transposed bound E.hom injective

open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (period; both)
open import DyadicPowers using (dyadic; natural)
open import DetectedDyadicAxis using (module Axis; Faithful)

open IsGroupHom

K = C 2 ⊕ C 8
Model = K ⊕ C 2

module At {G Y : Group₀} (c : Comm G) (all : Fin 32 ≃ fst G) (small : Bound 32 (fst G))
    (eight : (u : fst G) → Period 8 G u)
    (read : GroupHom G Y) (off : (x : fst G) → isInKer read (dyadic G 1 x))
    (x w : fst G) (long : ¬ Period 4 G x) (pair : Period 2 G w) (live : ¬ isInKer read w) where
  private
    module A = GroupStr (snd G)
    module V = GroupStr (snd K)
    module D = GroupStr (snd Y)
    module X = Axis 4 6 refl {G} x (eight x) using (base; f; invisible)
    module W = Axis 1 0 refl {G} w pair using (module Add; f)
    module F = W.Add c X.f using (detect; sum)
    f : GroupHom K G
    f = F.sum
    module Eight = Chart 7 (C 8) idGroupEquiv using (divide)

    abstract
      sees : ¬ isInKer read (pos 1 ℤ[ G ]· w)
      sees t = live (cong (fst read) (sym (A.·IdR w)) ∙ t)

      invisible : isInKer read (pos 4 ℤ[ G ]· x)
      invisible = cong (fst read) (multiply G x 2 2 ∙ cong ((pos 2 ℤ[ G ]· x) A.·_) (A.·IdR _))
        ∙ off (pos 2 ℤ[ G ]· x)

      faithful : Faithful f
      faithful = F.detect read sees (X.invisible read invisible) (X.base long)

      reduce : (k : ℕ) (u : fst K) → isInKer f u → Period (2 ^ k) K u → u ≡ V.1g
      reduce zero u p t = sym (V.·IdR u) ∙ t
      reduce (suc k) u p t = reduce k u p (faithful v
        (homPresℤ· f u (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ G ]·_) p ∙ rUnitℤ· G _)
        (cong (v V.·_) (sym (V.·IdR v)) ∙ sym (multiply K u 2 (2 ^ k)) ∙ t))
        where
        v : fst K
        v = pos (2 ^ k) ℤ[ K ]· u

      mono : isInjective f
      mono u p = reduce 3 u p (both {C 2} {C 8} 8 (period 1 4) (period 7 1) u)

      mark : fst f (fone , fzero) ≡ w
      mark = cong₂ A._·_ (A.·IdR w) (pres1 (snd X.f)) ∙ A.·IdR _

      bit : (i : fst (C 2)) → isInKer read (fst f (i , fzero)) → i ≡ fzero
      bit = ℤ/2-elim {A = λ i → isInKer read (fst f (i , fzero)) → i ≡ fzero}
        (λ _ → refl) (λ t → Empty.rec (live (cong (fst read) (sym mark) ∙ t)))

      halve : (u : fst K) (z : fst G) → fst f u ≡ dyadic G 1 z →
        Σ[ v ∈ fst K ] dyadic K 1 v ≡ u
      halve u z p = v , ≡-× (sym first) twice
        where
        four : Period 4 K u
        four = mono _ (homPresℤ· f u (pos 4)
          ∙ cong (pos 4 ℤ[ G ]·_) (p ∙ cong (z A.·_) (sym (A.·IdR _)))
          ∙ sym (multiply G z 4 2) ∙ eight z)
        q : Σ[ v ∈ fst (C 8) ] pos 2 ℤ[ C 8 ]· v ≡ snd u
        q = Eight.divide 3 2 refl (snd u) (cong snd four)
        twice : dyadic (C 8) 1 (fst q) ≡ snd u
        twice = cong (GroupStr._·_ (snd (C 8)) (fst q)) (sym (GroupStr.·IdR (snd (C 8)) _)) ∙ snd q
        v : fst K
        v = fzero , fst q
        b : fst K
        b = fst u , fzero
        eq : b V.· dyadic K 1 v ≡ u
        eq = ≡-× (GroupStr.·IdR (snd (C 2)) _) (GroupStr.·IdL (snd (C 8)) _ ∙ twice)
        first : fst u ≡ fzero
        first = bit _ (sym (D.·IdR _) ∙ cong (fst read (fst f b) D.·_)
          (sym (cong (fst read) (natural f 1 v) ∙ off (fst f v)))
          ∙ sym (pres· (snd (compGroupHom f read)) b (dyadic K 1 v))
          ∙ cong (fst (compGroupHom f read)) eq ∙ cong (fst read) p ∙ off z)

  module Finish = IndexTwoComplement.Along c f mono 16 (15 , refl)
    (invEquiv (factorEquiv {2} {8})) all small halve using (module E; chart)
  chart : GroupEquiv Model G
  chart = Finish.chart

  abstract
    first : fst (fst chart) ((fone , fzero) , fzero) ≡ w
    first = Finish.E.first (fone , fzero) ∙ mark

    second : fst (fst chart) ((fzero , fone) , fzero) ≡ x
    second = Finish.E.first (fzero , fone)
      ∙ cong₂ A._·_ (pres1 (snd W.f)) (A.·IdR x) ∙ A.·IdL _

-- Work directly with torsion in a larger group. This avoids
-- unfolding coordinates of a geometric generator in the proof.
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion)
open import KernelLabels using (widen)

module Primary {B Y : Group₀} (c : Comm B) (read : GroupHom B Y)
    (off : (v : fst B) → isInKer read (dyadic B 1 v)) where
  module A = Torsion B c 8
  Binary = A.group
  Long = Σ[ y ∈ fst B ] Period 8 B y × (¬ Period 4 B y)
  Marked : fst B → Type
  Marked b = Σ[ e ∈ GroupEquiv Model Binary ] fst (fst (fst e) ((fone , fzero) , fzero)) ≡ b
  private
    include : GroupHom Binary B
    include = fst , makeIsGroupHom (λ _ _ → refl)
    detector = compGroupHom include read
    abelian : Comm Binary
    abelian u v = kerGroup≡ A.scale (c (fst u) (fst v))

  abstract
    build : Bound 32 (fst Binary) → (b : fst B) → Period 2 B b → ¬ isInKer read b →
      Fin 32 ≃ fst Binary → Long → Marked b
    build small b pair live all (y , t , nz) = L.chart , cong fst L.first
      where
      v : fst Binary
      v = b , widen B 1 3 (2 , refl) b pair
      module L = At {Binary} {Y} abelian all small (λ u → kerGroup≡ A.scale (snd u))
        detector (λ u → off (fst u)) (y , t) v (λ a → nz (cong fst a))
        (kerGroup≡ A.scale pair) live
