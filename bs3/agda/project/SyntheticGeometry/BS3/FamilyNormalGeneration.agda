{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FamilyNormalGeneration where

-- A connected family over actual rotation torsors.  The fundamental
-- group surjects onto the finite group by literal carrier transport.
-- Loops fixing the coordinate lift to the actual marked family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.NormalGeneration
open import SyntheticGeometry.BS3.TorsorCoordinates
open import SyntheticGeometry.BS3.TorsorFundamentalGroup

module Family {ℓG ℓV ℓY : Level} (G : Group ℓG) {V : Type ℓV}
  (act : G .fst → V → V)
  (Y : Torsors.Torsor G → Type ℓY)
  (connected : (b : Torsors.Torsor G) → isConnected 2 (Y b))
  (t : Y (Torsors.origin G)) (u : Torsors.Coordinates G act (Torsors.origin G))
  (evaluate-is-equiv : isEquiv (Torsors.evaluate G {act = act})) where
  module T = Torsors G
  module R = Reader G
  private
    module G = GroupStr (G .snd)

  X : Type (ℓ-max (ℓ-suc ℓG) ℓY)
  X = Σ T.Torsor Y

  w : X
  w = T.origin , t

  E : X → Type (ℓ-max ℓG ℓV)
  E x = T.Coordinates act (x .fst)

  m : Σ X E
  m = w , u

  project : X → T.Torsor
  project = fst

  q : GroupHom (πGr 0 (X , w)) G
  q = compGroupHom (group-action-on-paths project w) R.torsor-pi-read

  project-connected : isConnectedFun 2 project
  project-connected b = isConnectedRetractFromIso 2
    (equivToIso (Fibration.fiberEquiv Y b)) (connected b)

  onto : (r : G .fst) → PT.∥ fiber (q .fst) r ∥₁
  onto r = PT.map (λ { (p , e) → ST.∣ p ∣₂ ,
    cong R.read e ∙ sym (R.carried (invEq T.torsor-loops r)) ∙ secEq T.torsor-loops r })
    (isConnectedSuc→isSurjection (isConnectedCong 1 project project-connected)
      (invEq T.torsor-loops r))

  based-coordinate : (p : w ≡ w)
    → T.evaluate {act = act} (subst E p u)
      ≡ act (G.inv (q .fst ST.∣ p ∣₂)) (T.evaluate {act = act} u)
  based-coordinate p = R.loop-coordinate act u (cong project p)

  module Kill {ℓK : Level} {K : Group ℓK}
    (f : GroupHom (πGr 0 (X , w)) K)
    (kill : (p : m ≡ m) → f .fst ST.∣ cong fst p ∣₂ ≡ GroupStr.1g (K .snd)) where
    private
      module K = GroupStr (K .snd)
      evaluation : T.Coordinates act T.origin ≃ V
      evaluation = T.evaluate {act = act} , evaluate-is-equiv

    fixed-kills : (x : πGr 0 (X , w) .fst)
      → act (G.inv (q .fst x)) (T.evaluate {act = act} u) ≡ T.evaluate {act = act} u
      → f .fst x ≡ K.1g
    fixed-kills = ST.elim (λ x → isSetΠ (λ _ → isProp→isSet (K.is-set _ _)))
      (λ p fixed → kill (ΣPathP (p , toPathP
        (sym (retEq evaluation (subst E p u))
          ∙ cong (invEq evaluation) (based-coordinate p ∙ fixed)
          ∙ retEq evaluation u))))

    normal-generation-on-family : (r : G .fst)
      → ((v : GroupHom G K) → v .fst r ≡ K.1g → (b : G .fst) → v .fst b ≡ K.1g)
      → act (G.inv G.1g) (T.evaluate {act = act} u) ≡ T.evaluate {act = act} u
      → act (G.inv r) (T.evaluate {act = act} u) ≡ T.evaluate {act = act} u
      → (x : πGr 0 (X , w) .fst) → f .fst x ≡ K.1g
    normal-generation-on-family r generates fix-id fix-r =
      SurjectiveFactor.killing-lifts q onto f
        (λ x e → fixed-kills x (cong (λ g → act (G.inv g) (T.evaluate {act = act} u)) e ∙ fix-id))
        r generates
        (λ x e → fixed-kills x (cong (λ g → act (G.inv g) (T.evaluate {act = act} u)) e ∙ fix-r))
