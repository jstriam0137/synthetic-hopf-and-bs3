{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialColumn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinRadialTarget as Upper
import HopfInvariantOne.Geometry.ColoredJoinTotalIncidence as Incidence
import HopfInvariantOne.Geometry.ColoredJoinPathNonincidence as Non
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R
import HopfInvariantOne.Geometry.ColoredJoinLoopCoefficients as Loop
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) where
  module U = Upper.At B b₀ m s t v using (module U; module L; module D; resolve; vanishes)
  module A = L.At B b₀ using (Total; chart; module A)
  module P = Loop.At B b₀ t ℤ/2 using (pull)
  module Bar = A.A using (Loops; face)
  module D = U.D.AtDegree ℤ/2 (s + t) using (differential)
  path : B → Type₀
  path b = b₀ ≡ b
  module Entry (u : L.Label m s) (f : Bar.Loops s → EM ℤ/2 t) where
    module Lower = R.Cohomology (A.Total u) ℤ/2 s t using (scalar)
    φ : (b : B) → L.Values (path b) u → typ (Loops s (EM∙ ℤ/2 (s + t)))
    φ b z = Lower.scalar .fst .fst (f (A.chart u .fst (b , z)))
    ψ : A.Total u → typ (Loops s (EM∙ ℤ/2 (s + t)))
    ψ z = Lower.scalar .fst .fst (f (A.chart u .fst z))
    module N = Non.At B b₀ m s (s + t) u v ℤ/2 ψ using (vanishes)
    module Q = Incidence.At B (λ b → L.colors m (path b)) s (s + t) (λ b → L.cell-label (path b) u) ℤ/2 φ
      (A.Total v) fst (λ x → Faces.native (path (x .fst)) v (x .snd)) using (class)
    value : coHom t ℤ/2 (A.Total v)
    value = U.U.coordinates .fst .fst (D.differential Q.class) v

    absent : ((i : F.Fin (suc (suc s))) → u ≡ Faces.selected v i .fst → ⊥) → value ≡ 0ₕ t
    absent neq = U.vanishes (D.differential Q.class) (N.vanishes neq)
