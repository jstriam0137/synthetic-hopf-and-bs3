{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.TorsorFundamentalGroup where

-- The fundamental-group reader is literal transport of the identity
-- element in the actual labelled-operation torsor family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties
open import SyntheticGeometry.BS3.TorsorCoordinates

group-action-on-paths : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
  → (f : X → Y) → (x : X) → GroupHom (πGr 0 (X , x)) (πGr 0 (Y , f x))
group-action-on-paths f x .fst = ST.map (cong f)
group-action-on-paths f x .snd = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    (λ p q → cong ST.∣_∣₂ (cong-∙ f p q)))

module Reader {ℓ : Level} (G : Group ℓ) where
  module T = Torsors G
  private
    module G = GroupStr (G .snd)
    module GT = GroupTheory G

  read : T.origin ≡ T.origin → G .fst
  read p = subst T.carrier p G.1g

  carried : (p : T.origin ≡ T.origin) → T.torsor-loops .fst p ≡ read p
  carried p = T.torsor-path-carrier p G.1g

  action-carried : {U V : T.Torsor} (p : U ≡ V) (g : G .fst) (x : T.carrier U)
    → subst T.carrier p (T.operation U g x) ≡ T.operation V g (subst T.carrier p x)
  action-carried {U} p g x = J
    (λ V p → subst T.carrier p (T.operation U g x) ≡ T.operation V g (subst T.carrier p x))
    (substRefl {B = T.carrier} (T.operation U g x)
      ∙ cong (T.operation U g) (sym (substRefl {B = T.carrier} x))) p

  read-product : (p q : T.origin ≡ T.origin) → read (p ∙ q) ≡ read p G.· read q
  read-product p q = substComposite T.carrier p q G.1g
    ∙ cong (subst T.carrier q) (sym (G.·IdR (read p)))
    ∙ action-carried q (read p) G.1g

  torsor-pi-read : GroupHom (πGr 0 T.Torsor∙) G
  torsor-pi-read .fst = ST.rec G.is-set read
  torsor-pi-read .snd = makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet (G.is-set _ _)) read-product)

  torsor-pi-readback : (p : T.origin ≡ T.origin)
    → torsor-pi-read .fst ST.∣ p ∣₂ ≡ T.torsor-loops .fst p
  torsor-pi-readback p = sym (carried p)

  turn-is-inverse : (g : G .fst) → read (T.turn g) ≡ G.inv g
  turn-is-inverse g = sym (T.torsor-path-carrier (T.turn g) G.1g)
    ∙ T.turn-on-regular g G.1g ∙ G.·IdL (G.inv g)

  turn-equiv : G .fst ≃ (T.origin ≡ T.origin)
  turn-equiv = compEquiv (isoToEquiv (iso G.inv G.inv GT.invInv GT.invInv))
    (invEquiv T.torsor-loops)

  loop-coordinate : {ℓA : Level} {A : Type ℓA} (act : G .fst → A → A)
    (v : T.Coordinates act T.origin) (p : T.origin ≡ T.origin)
    → T.evaluate {act = act} (subst (T.Coordinates act) p v)
      ≡ act (G.inv (read p)) (T.evaluate {act = act} v)
  loop-coordinate act v p = subst
    (λ p → T.evaluate {act = act} (subst (T.Coordinates act) p v)
      ≡ act (G.inv (read p)) (T.evaluate {act = act} v))
    (secEq turn-equiv p) (at-turn (invEq turn-equiv p))
    where
    at-turn : (g : G .fst)
      → T.evaluate {act = act} (subst (T.Coordinates act) (T.turn g) v)
        ≡ act (G.inv (read (T.turn g))) (T.evaluate {act = act} v)
    at-turn g = T.turn-on-coordinates act g v
      ∙ cong (λ h → act h (T.evaluate {act = act} v))
        (sym (GT.invInv g) ∙ cong G.inv (sym (turn-is-inverse g)))
