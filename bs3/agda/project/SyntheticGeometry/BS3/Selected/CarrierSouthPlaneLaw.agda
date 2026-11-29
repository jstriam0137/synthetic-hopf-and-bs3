{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlaneLaw where

-- Flat term-level readback of the complete native plane/read2 diagram.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as D
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as N
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierSouthPlanePasting as Pasting
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

cell : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B)
  → T.change (D.Reading.Reader.target input A B e) (D.Reading.Reader.raw input A B e)
    ≡ N.Reading.native-south input A B e
cell input A B e = sym (D.Reading.Reader.sequential input A B e)
  ∙ N.Reading.south-adjust input A B e

composition : (input : Signed.Info not) (A B : Type₀) (e : A ≃ B)
  → cong (D.Reading.send input A B e) (Pole.Global.image input B false)
      ∙ N.Reading.south-adjust input A B e
    ≡ D.Reading.Diagram.new input A B e
      ∙ D.Reading.Diagram.direct-image input A B e ∙ cell input A B e
composition input A B e = Pasting.Reading.composition input A B e
