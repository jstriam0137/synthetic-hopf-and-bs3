{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsTerminal where

-- The eighth fibre. Its sole observation x has boundary Sq¹ of
-- the bottom class in the seventh layer. Injection one degree beyond
-- the generator range uses the longer window for this boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin; fzero)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import FiniteApproximations using (FiniteType)
open import AdamsStage using (module State)
open import AdamsExtension using (Stage)
open import AdamsEight using (module Step₈)
open import AdamsProfiles
open import FreeSteenrodLayer using (module Layer)
open import SteenrodOnClasses using (first)
import SteenrodShift as Shift
open IsGroupHom

module At (s : Stage 22 24 P6 P7 R7) (v : Step₈.Choice s) where
  private module A = State P7 24 (fst s) (fst (snd s)) using (module S)
  module B = Step₈.M.B s using (Y; δ; ok; connected; finite; mono; module Chosen)
  module G = Step₈.M.At s v using (full)
  private module J = B.Chosen v using (observations; module N)
  module E = Layer P7 24 using (L; at; connected; fundamental; reads; expression; term)
  module E′ = Layer P8 23 using (L; at)

  X = B.Y
  K = EM∙ ℤ/2 32
  f : X →∙ K
  f = J.observations fzero
  x : coHomRed 32 ℤ/2 X
  x = ST.∣ f ∣₂
  a : coHomRed 32 ℤ/2 E.L
  a = E.fundamental 0

  axis : K →∙ E.L
  fst axis z (zero , _) = z
  fst axis z (suc i , p) = 0ₖ _
  snd axis = funExt λ { (zero , _) → refl ; (suc i , p) → refl }

  repeat : K →∙ E′.L
  fst repeat z (zero , _) = z
  snd repeat = funExt λ { (zero , _) → refl }

  module L = Shift.Boundary 23 A.S.q (isConnectedSubtr 25 1 (fst (fst (snd (snd s))))) E.connected
  module F = L.AtBound 47 ≤-refl

  inc : 32 ≤ 47
  inc = 15 , refl

  abstract
    connected : isConnected 25 (typ X)
    connected = B.connected
    finite : FiniteType (typ X)
    finite = B.finite

    bottom : coHomFun∙ 32 axis a ≡ ST.∣ idfun∙ K ∣₂
    bottom = cong (coHomFun∙ 32 axis) (E.reads fzero)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 32) refl)

    onto : (u : ℕ) → u ≤ 22 → isSurjective (coHomHom∙ {G = ℤ/2} (24 + u) f)
    onto u h y = T.map (λ z → coHomFun∙ d repeat (fst z) , C.compose f repeat (fst z) ∙
      C.homotopy (repeat ∘∙ f) J.N.S.q (λ g → funExt λ { (zero , _) → refl }) (fst z) ∙ snd z)
      (G.full u h y)
      where
      d : ℕ
      d = 24 + u
      module C = Exact.Functor ℤ/2 d

    image : fst (fst F.connects 32 inc) x ≡ fst (first {E.L} 32) a
    image = cong (λ z → fst (L.R.δ 32 z) x)
        (isProp≤ (≤-trans (suc-≤-suc inc) ≤-refl)
          (B.ok 8 _)) ∙ snd (v fzero) ∙ AbGroupStr.+IdR (snd (Cubical.Cohomology.EilenbergMacLane.Base.coHomRedGr 33 ℤ/2 E.L)) _
