{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.StableGeometricOperationDual as Span
import HopfInvariantOne.Geometry.IntrinsicAdamsSecondPage as Page
import HopfInvariantOne.Comparison.Homology as H

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Layer; Tower; sphere)
  module Single {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    module F = T.Layer layer using (a; k; obs; weak; minimum; simple; stable; upper)
    module S = Span.At F.obs (suc F.k) (suc F.k) (suc F.k) F.weak F.minimum F.minimum F.simple F.minimum using (module In)
    complete : (n r : ℕ) (ok : r ≤ w) (degree : 3 + n ≡ F.a + r) → Rel.At.G.Complete F.obs n
    complete n r ok degree = S.In.complete n (subst (_< F.a + F.a) (sym degree) (F.stable r ok))
      (subst (_≤ suc F.k + suc F.k) (sym degree) (F.upper r ok))
  module Triple {h : ℕ} {X : Pointed₀} (tree : T.Tower (3 + h) X) where
    module A = Single (tree .fst) using (module F; complete)
    module B = Single (tree .snd .fst) using (module F; complete)
    module C = Single (tree .snd .snd .fst) using (module F; complete)
    module In (n r : ℕ) (ok : r ≤ w) (degree : 3 + n ≡ C.F.a + r) where
      module P = Page.Three A.F.obs B.F.obs C.F.obs n using (geometric; linear; equivalence)
      abstract
        compare : AbGroupEquiv (H.Construction.Homology P.geometric) (H.Construction.Homology P.linear)
        compare = P.equivalence (A.complete (2 + n) r ok (cong suc (cong suc degree)))
          (B.complete (suc n) r ok (cong suc degree)) (C.complete n r ok degree)
