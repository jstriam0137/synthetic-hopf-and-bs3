{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SuppliedStageFiniteness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-cancelˡ; suc-≤-suc; splitℕ-≤; ≤SumLeft)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isContr→isFinSet)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected using (H⁰conn)
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Bound
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stage
import HopfInvariantOne.Geometry.FiniteAdamsStageSplitting as Split
import HopfInvariantOne.Geometry.AdamsStageFiniteKernel as Kernel
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
open import HopfInvariantOne.Geometry.FiniteAdamsFreeStep using (AtDegree)
import HopfInvariantOne.Continuation.ConnectedReducedRestriction as Red

remaining : ℕ → ℕ → ℕ
remaining zero i = 0
remaining (suc h) zero = suc h
remaining (suc h) (suc i) = remaining h i

module At (b w : ℕ) (fits : w ≤ b) where
  private
    module B = Bound.Window b w fits using (a; Connected; Finite)
    module T = Stage.Window b w fits using (Tower; Layer)
  Data : ℕ → Pointed₀ → Type₀
  Data h X = B.Connected h X × B.Finite h X

  module Next {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private module L = T.Layer layer using (k; a; weak; minimum; obs; kills-preceding; module S)
    abstract
      data-next : B.Finite (suc h) X → Data h L.S.next
      data-next finite .fst = Conn.StageConnectivity.next-connected L.obs L.a L.weak L.minimum
      data-next finite .snd r ok = Kernel.At.Zero.finite L.S.projection (suc L.k + r)
        (L.kills-preceding r ok) (Split.Window.At.finite b w fits layer r ok) (finite r ok)

  space : (h : ℕ) (X : Pointed₀) → T.Tower h X → ℕ → Pointed₀
  space zero X tree i = X
  space (suc h) X tree zero = X
  space (suc h) X tree (suc i) = space h (T.Layer.S.next (tree .fst)) (tree .snd) i

  data-at : (h : ℕ) (X : Pointed₀) (tree : T.Tower h X) → Data h X →
    (i : ℕ) → Data (remaining h i) (space h X tree i)
  data-at zero X tree e i = e
  data-at (suc h) X tree e zero = e
  data-at (suc h) X tree e (suc i) = data-at h _ (tree .snd) (Next.data-next (tree .fst) (e .snd)) i

  module Degrees (h : ℕ) (X : Pointed₀) (info : Data h X) where
    a = B.a h
    reduced : (d : ℕ) → d ≤ a + w → isFinSet (coHomRed d ℤ/2 X)
    reduced d bound with splitℕ-≤ a d
    ... | inr small = isContr→isFinSet (Red.At.contractible X ℤ/2 d
      (Conn.connected-type-≤ (2 + d) (suc a) (suc-≤-suc small) (info .fst)))
    ... | inl (r , p) = subst (λ q → isFinSet (coHomRed q ℤ/2 X)) eq
      (info .snd r (≤-+-cancelˡ {k = a} (subst (_≤ a + w) (sym eq) bound)))
      where eq = +-comm a r ∙ p
    ordinary : (d : ℕ) → d ≤ a + w → isFinSet (coHom d ℤ/2 (typ X))
    ordinary zero _ = EquivPresIsFinSet (invEquiv (H⁰conn connected ℤ/2 .fst)) (AtDegree 2)
      where connected = Conn.connected-type-≤ 2 (suc a) (≤SumLeft {n = 2}) (info .fst)
    ordinary (suc d) p = EquivPresIsFinSet (invEquiv (coHom≅coHomRed d ℤ/2 X .fst)) (reduced (suc d) p)
