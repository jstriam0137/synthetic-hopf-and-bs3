{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFifthBound where

-- The marked C₁₆ summand of π₂₅(S¹¹) contributes nothing to
-- ker E₅. The remaining summand has order two.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module DiscardCyclicAxis where
  -- A homomorphism trivial on the marked cyclic axis of an internal
  -- direct product has the same image as its restriction to the complement.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using
    (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; idGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ChosenCharts using (C; _⊕_)
  open import StemSeven.Cyclic120 using (module Chart)
  open import Cubical.Data.Sigma using (ΣPathP)
  open IsGroupHom

  module At (a : ℕ) {K G H : Group₀} (f : GroupHom G H)
    (e : GroupEquiv (C (suc (suc a)) ⊕ K) G) where
    private
      D = C (suc (suc a))
      module D = GroupStr (snd D)
      module V = GroupStr (snd K)
      module W = GroupStr (snd H)
      module M = Chart (suc a) D idGroupEquiv using (generates; generator)
      j : GroupHom D (D ⊕ K)
      j = (λ x → x , V.1g) , makeIsGroupHom (λ _ _ → ΣPathP (refl , sym (V.·IdR V.1g)))
      i : GroupHom K (D ⊕ K)
      i = (λ y → D.1g , y) , makeIsGroupHom (λ _ _ → ΣPathP (sym (D.·IdR D.1g) , refl))
      g = compGroupHom (GroupEquiv→GroupHom e) f
      u = compGroupHom j g
    rest = compGroupHom i g

    module Given (kill : isInKer f (fst (fst e) ((1 , tt) , V.1g))) where
      private
        abstract
          all : (x : fst D) → isInKer u x
          all x = cong (fst u) (sym (M.generates x)) ∙ homPresℤ· u M.generator (pos (fst x))
            ∙ cong (pos (fst x) ℤ[ H ]·_) kill ∙ rUnitℤ· H (pos (fst x))

          value : (x : fst D) (y : fst K) → fst g (x , y) ≡ fst rest y
          value x y = cong (fst g) (ΣPathP (sym (D.·IdR x) , sym (V.·IdL y)))
            ∙ pres· (snd g) (fst j x) (fst i y) ∙ cong (W._· fst rest y) (all x) ∙ W.·IdL _

      abstract
        cover : (z : fst H) → isInIm f z → isInIm rest z
        cover z = T.map λ { (v , t) → let x , y = invEq (fst e) v in
          y , sym (value x y) ∙ cong (fst f) (secEq (fst e) v) ∙ t }

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound)
open import SixHopfParity using (module L)
open import BinaryBounds using (Upper; module Along)
open import EighteenSixExact using (A₅; A₆; c₅; c₆; E₅)
open import EighteenFifthExact using (Z; module On)
open import EighteenFifthImage using (module OnSix)
open import FourteenOctonionKernel using (σ²₉)
open import FourteenSevenEleven using (marked-eleven)
open import TenBinaryChart using (σ²₁₁; module Q)
open import EighteenFifthSquare using (kills)
import LoopBoundaryAction

import SixJames
open IsGroupHom

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  module J = On h p using (module D; lift; upper)
  module X = L.With h J.D.j (λ _ → refl) 22
  module D = LoopBoundaryAction.At.Over 8 h J.D.j
    (isConnectedSubtr 3 3 J.D.first) J.lift 22 J.upper
  module With (m : Q.Mark Z σ²₁₁) where
    module V = DiscardCyclicAxis.At 14 D.edge (fst m)
    private
      abstract
        trivial : isInKer D.edge (fst (fst (fst m)) (Q.X.A.one , (0 , tt)))
        trivial = cong (fst D.edge) (snd m) ∙ D.vanishes σ²₉ kills

      module C = V.Given trivial using (cover)
    abstract
      kernel : (x : fst A₅) → isInKer E₅ x → isInIm V.rest x
      kernel x t = C.cover x (D.kernel x (X.lower x ∙ cong (Iso.inv X.adj) t
        ∙ pres1 (snd (L.Source.down 22))))

      bound : Upper {A₆} 32 c₆ → Upper {A₅} 32 c₅
      bound small = Along.extend c₅ c₆ E₅ 16 2 (fst V.rest) (OnSix.image h p small)
        (λ r x t → kernel x) (source-bound (fst V.rest) (fin-bound 2))

abstract
  upper : Upper {A₆} 32 c₆ → Upper {A₅} 32 c₅
  upper small r = T.rec2 (isPropBound _ _) (λ { (h , p) m → At.With.bound h p m small r })
    SixJames.extension marked-eleven
