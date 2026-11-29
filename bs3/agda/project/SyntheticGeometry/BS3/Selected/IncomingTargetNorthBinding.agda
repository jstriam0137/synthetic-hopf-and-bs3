{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetNorthBinding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.IncomingTargetNorthModel as Model
import SyntheticGeometry.BS3.Selected.IncomingTargetNorth as Final
import SyntheticGeometry.BS3.Selected.IncomingTargetInduction as Induction
import SyntheticGeometry.BS3.Selected.IncomingTargetPoint as Point
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetBeta as IncBeta
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetBeta as OutBeta
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module H = Final.Reading input B e k
  open Model.Reading input B e k using
    (module D; module P; module R; module O; module I; module S; module V; module N; f; g; m; h; j; core; plane)
  incoming : H.inH ≡ D.InH.word P.incoming
  incoming = IncBeta.Reading.incoming input Real B e k ∙ cong I.W.word (R.At.incoming true)
  outgoing : H.outH ≡ D.OutH.word P.outgoing
  outgoing = OutBeta.Reading.outgoing input Real B e k ∙ cong O.W.word (R.At.outgoing false)

  bind : D.Statement → H.Bridge
  bind square = cong₂ _∙_ core incoming ∙ square
    ∙ sym (cong₂ _∙_ (cong (cong D.whisker) outgoing) plane)

  diagram : D.Statement
  diagram = Induction.Induction.all f g _ (Point.Point.comparison f g _)
    S.u P.a m S.first S.before P.d S.v V.North.source-reading h
    P.bg P.cg P.dg j N.first N.before P.outgoing P.incoming I.v I.w I.change

  closed : cong (cong (λ frame → frame T.incoming)) H.X.face ∙ H.inH
    ≡ cong (cong (λ frame → frame T.incoming)) H.Y.face
  closed = H.incoming (bind diagram)
