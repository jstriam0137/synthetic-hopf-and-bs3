{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.RotationKernel where

-- The kernel of the literal torsor transport reader is the actual local
-- frame fundamental group.  The proof retains the full transported-loop
-- coordinate before set truncation and then compares the exact readers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.Functions.Fibration as Fib
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SyntheticGeometry.BS3.TorsorCoordinates using (module Torsors)
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (module Reader; group-action-on-paths)
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates using (coordinate-fiber)
import SyntheticGeometry.BS3.FiberLoopCount as Count
import SyntheticGeometry.BS3.LowerGeometry.KernelTwo as Two

module Family {ℓG ℓY : Level} (G : Group ℓG)
  (Y : Torsors.Torsor G → Type ℓY)
  (connected : (b : Torsors.Torsor G) → isConnected 2 (Y b))
  (t : Y (Torsors.origin G)) where
  private
    module G = GroupStr (G .snd)
    module T = Torsors G
    module Read = Reader G using (read; carried; torsor-pi-read)
  X = Σ T.Torsor Y
  w : X
  w = T.origin , t
  Total = πGr 0 (X , w)
  Local = πGr 0 (Y T.origin , t)
  q : GroupHom Total G
  q = compGroupHom (group-action-on-paths fst w) Read.torsor-pi-read

  private
    set-loops : isSet (T.origin ≡ T.origin)
    set-loops = T.torsors-groupoid _ _
    module Loops = Count.Construction Y T.origin t set-loops (connected T.origin)
      using (loop-coordinates; Over)
    raw : Total .fst → T.origin ≡ T.origin
    raw = ST.rec set-loops (cong fst)
    raw-coordinate : (g : Total .fst) → raw g ≡ Loops.loop-coordinates .fst g .fst
    raw-coordinate = ST.elim (λ _ → isProp→isSet (set-loops _ _)) (λ _ → refl)
    raw-fiber : fiber raw refl ≃ Local .fst
    raw-fiber = compEquiv
      (coordinate-fiber raw fst Loops.loop-coordinates (idEquiv (T.origin ≡ T.origin)) raw-coordinate refl)
      (compEquiv (Fib.fiberEquiv Loops.Over refl)
        (isoToEquiv (ST.setTruncIso
          (equivToIso (compPathlEquiv (sym (substRefl {B = Y} t)))))))
    reader-coordinate : (g : Total .fst) → T.torsor-loops .fst (raw g) ≡ q .fst g
    reader-coordinate = ST.elim (λ _ → isProp→isSet (G.is-set _ _))
      (λ p → Read.carried (cong fst p))
    reader-unit : T.torsor-loops .fst refl ≡ G.1g
    reader-unit = Read.carried refl ∙ substRefl {B = T.carrier} G.1g

  kernel-fiber : fiber (q .fst) G.1g ≃ Local .fst
  kernel-fiber = compEquiv
    (Σ-cong-equiv-snd {A = Total .fst} {B = λ g → q .fst g ≡ G.1g}
      {B' = λ g → q .fst g ≡ T.torsor-loops .fst refl}
      (λ _ → compPathrEquiv (sym reader-unit)))
    (compEquiv (invEquiv (coordinate-fiber raw (q .fst) (idEquiv (Total .fst))
      T.torsor-loops reader-coordinate refl)) raw-fiber)

  private
    project-connected : isConnectedFun 2 (fst {A = T.Torsor} {B = Y})
    project-connected b = isConnectedRetractFromIso 2
      (equivToIso (Fib.fiberEquiv Y b)) (connected b)

  onto : (r : G .fst) → PT.∥ fiber (q .fst) r ∥₁
  onto r = PT.map (λ { (p , e) → ST.∣ p ∣₂ ,
    cong Read.read e ∙ sym (Read.carried (invEq T.torsor-loops r)) ∙ secEq T.torsor-loops r })
    (isConnectedSuc→isSurjection (isConnectedCong 1 fst project-connected)
      (invEq T.torsor-loops r))

  module WithTwo (local-two : PT.∥ Local .fst ≃ Bool ∥₁) where
    kernel-two : PT.∥ fiber (q .fst) G.1g ≃ Bool ∥₁
    kernel-two = PT.map (compEquiv kernel-fiber) local-two
    module Kernel = Two.Cover q kernel-two using (only; exponent)
    open Kernel public
