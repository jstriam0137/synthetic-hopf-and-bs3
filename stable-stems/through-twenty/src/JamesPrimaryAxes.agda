{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesPrimaryAxes where

-- At an odd prime the James splitting gives a chart on each even
-- sphere. If the upper factor is cyclic in the metastable range,
-- use the Whitehead square itself for the second axis.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import PrimaryVanishing using (Free)
open import MultipleLift using (Divides)
open import RelativeMultiple using (Killed)

private module ExactPrimaryAxes where
  -- Replace the second axis of a finite primary chart by the map
  -- entering an exact sequence. Double suspension lifts the first
  -- coordinate. Projecting a lift of the difference back to p-torsion
  -- gives the second. The old chart is used only for cardinality.

  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion; module At)
  open import StemSeven.CoprimeSplit using (product; module On)
  open import ThreeByThree using (send)
  open import CyclicStabilization using (combine)
  import FiniteSurjectionEquiv
  import TorsionLifts
  open IsGroupHom

  module Column (p : ℕ) {B Y Z : Group₀} (b : Comm B) (c : Comm Y)
      (F : GroupHom Y Z) (P : GroupHom B Y)
      (exact : (y : fst Y) → isInKer F y → isInIm P y)
      (m : ℕ) (u : Inverse p m) (bound : Killed (p · m) B) where
    module D = Torsion B b p
    module U = Torsion Y c p
    private
      module S = On.Split B b p m u
      P₀ = At.restriction b c P p

    abstract
      hit : (y : fst U.group) → isInKer F (fst y) → isInIm P₀ y
      hit (y , r) t = T.map (λ { (v , q) → (fst S.projector v , S.lands v (bound v)) ,
        kerGroup≡ U.scale (homPresℤ· P (pos m ℤ[ B ]· v) (pos (fst u))
          ∙ cong (pos (fst u) ℤ[ Y ]·_) (homPresℤ· P v (pos m)
            ∙ cong (pos m ℤ[ Y ]·_) q) ∙ snd u Y y r) }) (exact y t)

    module Only (gap : Free p Z) (fin : isFinSet (fst D.group)) (prior : GroupEquiv D.group U.group) where
      private
        onto : isSurjective P₀
        onto y = hit y (gap _ (send {n = p} F (fst y) (snd y)))
        module T₀ = FiniteSurjectionEquiv.At fin (GroupStr.is-set (snd D.group))
          (GroupStr.is-set (snd U.group)) (fst prior) (fst P₀) onto

      equivalence : GroupEquiv D.group U.group
      equivalence = (fst P₀ , T₀.equiv) , snd P₀

  module Along (p : ℕ) {X B Y Z : Group₀} (a : Comm X) (b : Comm B) (c : Comm Y)
      (E : GroupHom X Y) (F : GroupHom Y Z) (P : GroupHom B Y)
      (square : Divides p (compGroupHom E F))
      (exact : (y : fst Y) → isInKer F y → isInIm P y)
      (m : ℕ) (u : Inverse p m) (bound : Killed (p · m) B) where
    module A = Torsion X a p
    module D = Torsion B b p
    module U = Torsion Y c p
    private
      module N = GroupStr (snd U.group)
      module V = GroupStr (snd Y)
      module W = GroupStr (snd Z)
      module R₀ = Column p b c F P exact m u bound
      comm : Comm U.group
      comm x y = kerGroup≡ U.scale (c (fst x) (fst y))
      E₀ = At.restriction a c E p
      P₀ = At.restriction b c P p
      pair = combine comm E₀ P₀

      abstract
        onto : isSurjective pair
        onto y = T.rec T.squash₁ (λ { (v , r , q) →
          let x = fst E₀ (v , r) in T.map (λ { (w , t) → ((v , r) , w) , kerGroup≡ U.scale
            (cong (fst x V.·_) (cong fst t) ∙ V.·Assoc _ _ _
             ∙ cong (V._· fst y) (V.·InvR _) ∙ V.·IdL _) })
            (R₀.hit (N.inv x N.· y)
              (pres· (snd F) _ _ ∙ cong (W._· fst F (fst y))
                (presinv (snd F) _ ∙ cong W.inv q) ∙ W.·InvL _)) })
          (TorsionLifts.lift (compGroupHom E F) p square _ (send {n = p} F (fst y) (snd y)))

    module With {L R : Group₀} (left : GroupEquiv L A.group) (right : GroupEquiv R D.group)
        (fin : isFinSet (fst (DirProd L R))) (prior : GroupEquiv (DirProd A.group D.group) U.group) where
      private
        module T₀ = FiniteSurjectionEquiv.At (EquivPresIsFinSet (fst (product left right)) fin)
          (GroupStr.is-set (snd (DirProd A.group D.group))) (GroupStr.is-set (snd U.group))
          (fst prior) (fst pair) onto
      chart : GroupEquiv (DirProd L R) U.group
      chart = compGroupEquiv (product left right) ((fst pair , T₀.equiv) , snd pair)

      first : (x : fst L) → fst (fst (fst chart) (x , GroupStr.1g (snd R))) ≡ fst E (fst (fst (fst left) x))
      first x = cong (fst E (fst (fst (fst left) x)) V.·_)
        (cong (fst P) (cong fst (pres1 (snd right))) ∙ pres1 (snd P)) ∙ V.·IdR _

      second : (x : fst R) → fst (fst (fst chart) (GroupStr.1g (snd L) , x)) ≡ fst P (fst (fst (fst right) x))
      second x = cong (V._· fst P (fst (fst (fst right) x)))
        (cong (fst E) (cong fst (pres1 (snd left))) ∙ pres1 (snd E)) ∙ V.·IdL _

open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Constructors using (isFinSet×)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse)
open import PrimeTransfer using (Reduced; module Along)
import OddJamesSuspension
import PrimePairTransfer
import PrimaryCompare
import CyclicSubgroupChart

private
  finite : (i : ℕ) → isFinSet (fst (C (suc i)))
  finite i = suc i , T.∣ invEquiv (SumFin≃Fin (suc i)) ∣₁

module At (r t q : ℕ) (u : Inverse (2 + q) 2) where
  p = 2 + q
  module J = OddJamesSuspension.At r p u t
  open J public using (comm; E) renaming (Target to G)
  module Primary = Torsion G comm p
  module Low = Torsion J.Low J.low-comm p

  module Single (gap : Free p J.High) (small : Reduced p J.Low) where
    module A = Along p J.low-comm comm E (J.divide gap) small
    open A public using (equivalence; reduce) renaming (target to reduced)
    module Mark (k : ℕ) (left : GroupEquiv (C (2 + k)) Low.group)
        (x : fst J.Low) (h : fst (fst (fst left) fone) ≡ x) where
      chart = compGroupEquiv left equivalence
      generator = fst E x
      marked : fst (fst (fst chart) fone) ≡ generator
      marked = cong (fst E) h

  module Cyclic (m n : ℕ) (v : Inverse p (suc m)) (size : p · suc m ≡ suc n)
      (right : GroupEquiv (C (suc n)) J.High) where
    module Upper = CyclicSubgroupChart.At J.high-comm q m n size right
    abstract
      bound : Killed (p · suc m) J.High
      bound = subst (λ j → Killed j J.High) (sym size) Upper.A.period

      small : Reduced p J.High
      small = PrimaryCompare.reduce {J.High} p (suc m) v
        (subst (λ j → Killed j J.High) (·-comm p (suc m)) bound)

  module Only (m n : ℕ) (v : Inverse p (suc m)) (size : p · suc m ≡ suc n)
      (right : GroupEquiv (C (suc n)) J.High) (gap : Free p J.Low) where
    private
      module C₀ = Cyclic m n v size right
      module Prior = Along p J.high-comm comm J.axis (J.divide-axis gap) C₀.small
    open Prior public using (reduce) renaming (target to reduced)

    module Exact {Z : Group₀} (F : GroupHom G Z) (P : GroupHom J.High G)
        (exact : (y : fst G) → isInKer F y → isInIm P y) (clear : Free p Z) where
      private
        module R = ExactPrimaryAxes.Column p J.high-comm comm F P exact (suc m) v C₀.bound
        module M = R.Only clear (EquivPresIsFinSet (fst C₀.Upper.chart) (finite (suc q))) Prior.equivalence
      chart = compGroupEquiv C₀.Upper.chart M.equivalence
      high = pos (suc m) ℤ[ J.High ]· C₀.Upper.A.generator
      generator = fst P high
      marked : fst (fst (fst chart) fone) ≡ generator
      marked = cong (fst P) C₀.Upper.marked

  module Pair (m n : ℕ) (v : Inverse p (suc m)) (size : p · suc m ≡ suc n)
      (right : GroupEquiv (C (suc n)) J.High) (small : Reduced p J.Low) where
    private module C₀ = Cyclic m n v size right
    module Upper = C₀.Upper
    private
      module Prior = PrimePairTransfer.At p J.low-comm J.high-comm comm E J.axis J.square small C₀.small
    open Prior public using (reduced; reduce)

    module Exact {Z : Group₀} (F : GroupHom G Z) (P : GroupHom J.High G)
        (square : Divides p (compGroupHom E F))
        (exact : (y : fst G) → isInKer F y → isInIm P y) where
      private
        module R = ExactPrimaryAxes.Along p J.low-comm J.high-comm comm E F P square exact
          (suc m) v C₀.bound
      module Mark (k : ℕ) (left : GroupEquiv (C (2 + k)) Low.group)
          (x : fst J.Low) (h : fst (fst (fst left) fone) ≡ x) where
        private
          module V = R.With left Upper.chart
            (isFinSet× (_ , finite (suc k)) (_ , finite (suc q))) Prior.equivalence
        open V public using (chart)
        suspended = fst E x
        high = pos (suc m) ℤ[ J.High ]· Upper.A.generator
        whitehead = fst P high
        abstract
          first : fst (fst (fst chart) (fone , fzero)) ≡ suspended
          first = V.first fone ∙ cong (fst E) h

          second : fst (fst (fst chart) (fzero , fone)) ≡ whitehead
          second = V.second fone ∙ cong (fst P) Upper.marked
