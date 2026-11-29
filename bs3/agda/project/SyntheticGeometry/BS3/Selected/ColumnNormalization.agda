{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ColumnNormalization where

-- Cancellation of auxiliary prefix/pair gauges for every complete
-- column, before any actual hemisphere or cap is specialized.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.UnitPrefix as Prefix
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U

private variable ℓ : Level

identity-pair : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → congFunct (λ x → x) p q ≡ refl
identity-pair p q = cong (cong fst)
  (isContr→isProp (isContr→isContrPath (F.contractible p q) _ _)
    (F.functor (λ x → x) p q) refl)

module Construction (input : Signed.Info not) (B : Type₀) where
  module L = Longitude.Construction input B
    using (module P; module Literal; module C; module At; strip-prefix)
  module P = L.P using (Q; Sphere; shape; plane; mirror)

  north : sym (cong P.plane (input .fst (J.inl true))) ≡ U.arc (J.inl true)
  north = cong sym (L.Literal.selected-pole true)
    ∙ symDistr (J.push false (J.inl true)) (sym (J.push true (J.inl true)))
  south : cong P.plane (input .fst (J.inl false)) ≡ U.arc (J.inl false)
  south = L.Literal.selected-pole false
  reflected : (q : P.Q)
    → sym (J.push false (P.mirror q) ∙ sym (J.push true (P.mirror q))) ≡ U.arc (P.mirror q)
  reflected q = cong sym (sym (symDistr (J.push true (P.mirror q)) (sym (J.push false (P.mirror q)))))

  direct : (q : P.Q) → O.Column (P.shape q)
    → R.Oriented (U.arc (J.inl true)) (U.arc (J.inl false)) (U.arc q) (U.arc (P.mirror q))
  direct q c = Edges.change north south refl (reflected q) (Longitude.read c true false)

  module At (q : P.Q) where
    module A = L.At q using (north-prefix; south-prefix; outgoing; incoming;
      normalize; normalized-column)
    np = sym A.north-prefix
    sp = sym A.south-prefix
    op = sym A.outgoing
    ip = sym A.incoming
    an = L.Literal.at-north
    ms = L.Literal.moved-pole false
    reflected-native = cong sym (U.arc-flip P.mirror q)

    north-cancel : np ∙ an ≡ north
    north-cancel = assoc np (cong sym (L.Literal.moved-pole true))
        (symDistr (J.push false (J.inl true)) (sym (J.push true (J.inl true))))
      ∙ cong (_∙ symDistr (J.push false (J.inl true)) (sym (J.push true (J.inl true))))
        (sym (cong-∙ sym (sym (L.strip-prefix (J.inl true))) (L.Literal.moved-pole true))
          ∙ cong (cong sym) (Prefix.cancel (L.Literal.selected-pole true)))
    south-cancel : sp ∙ ms ≡ south
    south-cancel = Prefix.cancel (L.Literal.selected-pole false)
    outgoing-cancel : op ∙ refl ≡ refl
    outgoing-cancel = cong (λ e → sym e ∙ refl)
        (identity-pair (J.push true q) (sym (J.push false q)))
      ∙ sym (rUnit refl)
    incoming-cancel : ip ∙ reflected-native ≡ reflected q
    incoming-cancel = cong (ip ∙_)
        (cong-∙ sym (L.C.incoming true false q)
          (sym (symDistr (J.push true (P.mirror q)) (sym (J.push false (P.mirror q))))))
      ∙ compPathl-cancel ip (reflected q)

    prefix-pair : (c : O.Column (P.shape q))
      → Edges.change np sp refl refl
          (Edges.change refl refl op ip (Longitude.read c true false))
        ≡ Edges.change np sp op ip (Longitude.read c true false)
    prefix-pair c = Edges.compose-change refl refl op ip np sp refl refl (Longitude.read c true false)
      ∙ (λ i → Edges.change (lUnit np (~ i)) (lUnit sp (~ i))
        (rUnit op (~ i)) (rUnit ip (~ i)) (Longitude.read c true false))

    comparison : (c : O.Column (P.shape q)) → A.normalized-column c ≡ direct q c
    comparison c = cong (Edges.change an ms refl reflected-native) (prefix-pair c)
      ∙ Edges.compose-change np sp op ip an ms refl reflected-native (Longitude.read c true false)
      ∙ (λ i → Edges.change (north-cancel i) (south-cancel i)
        (outgoing-cancel i) (incoming-cancel i) (Longitude.read c true false))

  open At using (comparison) public

