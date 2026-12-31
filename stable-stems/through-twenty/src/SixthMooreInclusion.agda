{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthMooreInclusion where

open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)

private module SixthGapTwenty where
  import LoopFibreExtension
  import FibreGapShift
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

  -- The first comparison fibre has a gap in degree twenty-one. This
  -- removes degree twenty from its relative fibre, with all coefficients.
  open import Cubical.Foundations.Equiv using (fiber)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.HITs.Sn using (S₊)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import CellObstruction using (Null)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
  open import SevenRestriction using (U; V; module Domain)

  module Over (h : U → V) (c : fiber h refl) (j : S₊ 6 → fiber h refl)
      (cj : isConnectedFun 17 j) (cc : isConnected 7 (fiber h refl)) (A : AbGroup ℓ-zero) where
    private
      Z = EM A 21
      F = fiber h refl
      G = fiber j c

      abstract
        gap : (f : F → Z) → Null f
        gap f = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ q → v (fst c) , sym (funExt t) ∙ cong (λ g x → g (fst x)) q)
          (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 2 2 refl)
            ST.∣ v ∣₂ ST.∣ (λ _ → v (fst c)) ∣₂)) })
          (LoopFibreExtension.On.extend 6 11 11 h j (isConnectedFunSubtr 11 6 j cj)
            (isConnectedFunSubtr 23 1 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12)))
            (isConnectedSubtr 19 3 (isConnectedEM {G' = A} 21))
            (isConnectedSubtr 9 13 (isConnectedEM {G' = A} 21)) (hLevelEM A 21) f)

    open FibreGapShift.At 6 17 6 20 c j cj cc A (hLevelEM A 21)
      (isConnectedSubtr 9 13 (isConnectedEM {G' = A} 21)) gap public using (vanish)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import CellObstruction using (Null)
open import StemSeven.Cyclic120 using (module Chart)
open import HigherStems.ScalarComposition using (source-degree)
open import SevenRestriction using (encode; u)
import JamesCupLift
import SixthFibre
import EleventhSixthKernel
import SixthMoore
import SixthGapNext
import SixthFibreGap
import MooreSixteen
open import TripleCriterion using (higher)
open IsGroupHom
open ST using (∣_∣₂)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; contractible; weaken; sphere; pushout)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)

import RelativeMooreDetection

-- The Moore approximation of the second James fibre is sufficiently
-- connected to detect the composite of its bottom class with α₁.
private
  module M = SixthMoore.At 1 using (module Over; X; connected; d)
  module Cup = JamesCupLift.At 4 using (Agreement; James)

  unit-dim : (n : ℕ) → Dimension ℓ-zero n Unit
  unit-dim zero = contractible (tt , λ _ → refl)
  unit-dim (suc n) = weaken (unit-dim n)

  dim : Dimension ℓ-zero 17 (typ M.X)
  dim = pushout 16 (λ _ → tt) (fst M.d) (sphere 16) (unit-dim 17) (weaken (sphere 16))

  module Detect (X : Pointed₀) (c : isConnected 17 (typ X))
    (e : GroupEquiv (ℤGroup/ 3) (π'Gr 15 X)) (gap : isContr (π' 17 X))
    (w : S₊∙ 16 →∙ X) (mark : ∣ w ∣₂ ≡ fst (fst e) (1 , tt))
    (q : w ∘∙ M.d ≡ const∙ _ X)
    (quiet : (A : AbGroup ℓ-zero) → (f : typ X → EM A 19) → Null f) where
    open M.Over X c e gap w mark q public using (module C; seventeen; include)
    module R = C.In 16 (13 , refl) using (lifts)
    module B = C.In 18 (11 , refl)
    abstract
      eighteen : isContr (π' 18 X) → isConnected 20 (typ C.Y)
      eighteen gap' = higher C.Y 17 seventeen (1π' 18 , λ y →
        T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 17)))
        ∙ cong (fst (C.L.A→B 17)) (isContr→isProp gap' _ v) ∙ t })
        (R.lifts (λ v _ → isContr→isProp MooreSixteen.seventeen v _) y))

      accurate : isContr (π' 18 X) → ((A : AbGroup ℓ-zero) → (f : typ X → EM A 20) → Null f)
        → isConnectedFun 21 (fst include)
      accurate gap' next = isConnectedComp fst (fst K.cogap) 21
        (λ z → isConnectedRetractFromIso 21
          (invIso (fiberProjIso _ (λ x → fst K.quotient x ≡ pt C.Y) z)) (isConnectedPath 21 high _ _))
        (isConnectedFunSubtr 21 10 _ (K.Connectivity.cogap-connected 16 15 M.connected basic))
        where
        module K = Cogap include
        basic : isConnectedFun 16 (fst include)
        basic = isConnectedFunCancel' (fst include) (λ _ → tt) 16
          (isConnected→isConnectedFun _ c)
          (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 M.connected))
        higher₁ : isConnected 21 (typ C.Y)
        higher₁ = RelativeMooreDetection.At.rise include 17 dim (eighteen gap') quiet
        high : isConnected 22 (typ C.Y)
        high = RelativeMooreDetection.At.rise include 18 (weaken dim) higher₁ next

  repr : {X : Pointed₀} (x : π' 16 X) →
    T.∥ Σ[ w ∈ (S₊∙ 16 →∙ X) ] ∣ w ∣₂ ≡ x ∥₁
  repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F; connected; chart)
  X = G.fib
  H = π'Gr 18 X
  private
    cj : isConnectedFun 17 (fst D.j)
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 17 (fiber (fst D.j) z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 5 D.first) (pt F.fib) y))
    quiet = SixthGapNext.Over.vanish (fst h) (pt F.fib) (fst D.j) cj (isConnectedSubtr 6 1 D.first)
    module L = Chart 2 (π'Gr 15 X)

  abstract
    three : (v : π' 16 X) → pos 3 ℤ[ π'Gr 15 X ]· v ≡ 1π' 16
    three v = T.rec (ST.squash₂ _ _) (λ e → L.period e v) chart

    comparison : T.∥ Σ[ v ∈ (M.X →∙ X) ] isConnectedFun 21 (fst v) ∥₁
    comparison = T.rec T.squash₁ (λ e →
      T.rec T.squash₁ (λ { (w , mark) → T.map (λ q →
        let module U = Detect X connected e (EleventhSixthKernel.On.fibre h p) w mark q quiet in
        U.include , U.accurate (SixthFibreGap.At.fibre h p)
          (SixthGapTwenty.Over.vanish (fst h) (pt F.fib) (fst D.j) cj D.first))
        (Iso.fun ST.PathIdTrunc₀Iso (source-degree 15 3 w ∙ three ∣ w ∣₂)) })
      (repr (fst (fst e) (1 , tt)))) chart
