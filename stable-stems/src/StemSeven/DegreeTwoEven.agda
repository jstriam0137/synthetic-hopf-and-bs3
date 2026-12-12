{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DegreeTwoEven where

-- Reduction of the top integral class on the cone is nonzero:
-- otherwise the mod-two generator on the source sphere extends
-- to the old skeleton, where it factors through a degree-two map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; ·lCancel; _·_)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.SeventhFactor as Top
import StemSeven.SeventhBoundary as Bound
import StemSeven.ConeFactor as F
import StemSeven.NineRunLift as Cell
import StemSeven.ConeBoundary as D

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as M
import Cubical.Homotopy.EilenbergMacLane.Base as Em
open import HopfInvariantOne.Geometry.CircleSuspensionStability
  using (cup-loop; cup-loop-equivalence)
import StemThree.SphericalModTwoReadout as Read
open import StemSeven.CupIteration using (gen; red; link; nonzero; point)
open import StemSeven.DegreeTwoCell using (Twice; module U)
import StemSeven.DegreeTwoCell as Two
import StemSeven.CubeSuspension as S

module Detect where
  E = EM ℤ/2 7
  Z = ℤGroup/ 2
  abstract
    even : (v : S₊ 7 → S₊ 7) → Twice v → (f : S₊ 7 → E) →
      (u : S₊ 7 → E) → ¬ ((s : S₊ 7) → u s ≡ Em.0ₖ 7) → ¬ (f ∘ v ≡ u)
    even v (p , d) f u live h = Tr.rec isProp⊥ (λ r → contra r)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (isConnectedEM {G' = ℤ/2} 7))
        (f (ptSn 7)) (Em.0ₖ 7)))
      where
      contra : (r : f (ptSn 7) ≡ Em.0ₖ 7) → ⊥
      contra r =
        let a = ST.∣ f , r ∣₂
            nz : ¬ (M.coHomFun∙ 7 (v , p) a ≡ M.0ₕ∙ 7)
            nz q = T.rec isProp⊥ (λ k → live (funExt⁻ (sym h ∙ cong fst k)))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = (f , r) ∘∙ (v , p)}
                {b = const∙ _ (EM∙ ℤ/2 7)}) q)
            t = Read.readout 5 {X = S₊∙ 7} (v , p) a nz
            z = compGroupHom (GroupIso→GroupHom (π'Gr≅πGr 6 (S₊∙ 7))) (fst t)
            two : (x : fst Z) → pos 2 ℤ[ Z ]· x ≡ GroupStr.1g (snd Z)
            two = ℤ/2-elim refl refl
        in snotz (cong fst (sym (snd t) ∙ cong (fst z) d ∙ homPresℤ· z U.v (pos 2) ∙ two _))


