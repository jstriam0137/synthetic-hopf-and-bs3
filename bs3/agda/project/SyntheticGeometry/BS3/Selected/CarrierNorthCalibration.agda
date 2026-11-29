{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCalibration where

-- Concrete north-pole reduction.  The arbitrary complete source-panel
-- comparison is replaced by the exact circle normalizer image before
-- applying the hemisphere chart.  No target path space is truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierNorthSourceData as Fixed
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Rebase
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TwoPoleCapExtraction as Extraction
import SyntheticGeometry.BS3.Selected.ConeReader as Reader

module Source (input : Signed.Info not) where
  module CommonSource = Common.CircleSource input
  open Fixed.Source input public hiding (module CommonSource)

  source-projection : cong (λ c → c .fst .fst) CommonSource.complete-caps
    ≡ source-to-caps
  source-projection = isContr→isProp
    (isContr→isContrPath (P.squares-contractible S.north)
      (P.panel .fst S.north) (CommonSource.caps .fst .fst)) _ _

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Src = Source input
  module M = Image.Reading input A B e k
  module I = Induced.Reading input A B e k
  module C = Common.Reading input A B e k

  send : Src.SourceSquare → R.Oriented (I.observation .snd .snd S.north)
    (I.observation .snd .snd S.south) (I.observation .snd .snd S.north)
    (I.observation .snd .snd S.south)
  send = E.mapped M.f (I.reads S.north) (I.reads S.south)
    (I.reads S.north) (I.reads S.south)

  read-cell : (u : Reader.Panels Src.CommonSource.observation)
    → Src.P.Read.action I.reading u .fst S.north ≡ send (u .fst S.north)
  read-cell u = sym (substCommSlice Reader.Panels
    (λ z → R.Oriented (z .snd .snd S.north) (z .snd .snd S.south)
      (z .snd .snd S.north) (z .snd .snd S.south))
    (λ z d → d .fst S.north) (I.reading .snd) (Reader.map-panel M.f u))

  source-action : Src.P.Read.action I.reading Src.P.panel
    ≡ Src.P.Read.action I.reading Src.CommonSource.panel
  source-action = cong (Src.P.Read.action I.reading) Src.CommonSource.complete-source

  exact-image : cong (λ p → p .fst S.north) source-action ∙ read-cell Src.CommonSource.panel
    ≡ read-cell Src.P.panel ∙ cong send Src.source-to-caps
  exact-image = Square→compPath (λ t u → read-cell (Src.CommonSource.complete-source t) u)
    ∙ cong (read-cell Src.P.panel ∙_) (cong (cong send) Src.source-projection)

  private
    cap-action-naturality :
      cong (T.extract {z = I.observation}) source-action
        ∙ T.extract-action M.f (I.reading .snd) Src.CommonSource.panel
      ≡ T.extract-action M.f (I.reading .snd) Src.P.panel
        ∙ cong (T.action M.f C.marking) Src.CommonSource.complete-caps
    cap-action-naturality = Square→compPath
      (λ t u → T.extract-action M.f (I.reading .snd) (Src.CommonSource.complete-source t) u)

    complete-image-expansion : C.complete-image
      ≡ cong (T.extract {z = I.observation}) source-action
        ∙ T.extract-action M.f (I.reading .snd) Src.CommonSource.panel
        ∙ C.circle-composition
    complete-image-expansion = assoc
        (T.extract-action M.f (I.reading .snd) Src.P.panel)
        (cong (T.action M.f C.marking) Src.CommonSource.complete-caps) C.circle-composition
      ∙ cong (_∙ C.circle-composition) (sym cap-action-naturality)
      ∙ sym (assoc (cong (T.extract {z = I.observation}) source-action)
        (T.extract-action M.f (I.reading .snd) Src.CommonSource.panel) C.circle-composition)

  cap-cell : T.Caps C.Target.boundary → Squares.North C.Target.boundary
  cap-cell c = c .fst .fst
  new-read : C.image-caps .fst .fst ≡ send (Src.CommonSource.panel .fst S.north)
  new-read = Squares.north-action M.f
    {n = Src.P.n} {s = Src.P.s}
    {r = λ { true → Src.P.leg S.north ; false → Src.P.leg S.south }}
    {t = λ { true → I.observation .snd .snd S.north
           ; false → I.observation .snd .snd S.south }}
    (λ { true → I.reads S.north ; false → I.reads S.south })
    (T.extract {z = Src.CommonSource.observation} Src.CommonSource.panel)

  private
    extract-new : T.extract {z = I.observation}
        (Src.P.Read.action I.reading Src.CommonSource.panel) ≡ C.image-caps
    extract-new = T.extract-action M.f (I.reading .snd) Src.CommonSource.panel
    extraction-readback : cong cap-cell extract-new ∙ new-read
      ≡ read-cell Src.CommonSource.panel
    extraction-readback = Extraction.north (I.reading .snd)
      (Reader.map-panel M.f Src.CommonSource.panel)

    source-path = cong (λ p → p .fst S.north) source-action
    final-path = cong cap-cell C.circle-composition
    undo-read : cong cap-cell extract-new ≡ read-cell Src.CommonSource.panel ∙ sym new-read
    undo-read = sym (compPathr-cancel (sym new-read) (cong cap-cell extract-new))
      ∙ cong (_∙ sym new-read) extraction-readback
    projected-expansion : cong cap-cell C.complete-image
      ≡ source-path ∙ cong cap-cell extract-new ∙ final-path
    projected-expansion = cong (cong cap-cell) complete-image-expansion
      ∙ congFunct cap-cell (cong (T.extract {z = I.observation}) source-action)
        (extract-new ∙ C.circle-composition)
      ∙ cong (source-path ∙_) (congFunct cap-cell extract-new C.circle-composition)

  common-square-comparison : cong cap-cell C.complete-image
    ≡ read-cell Src.P.panel ∙ cong send Src.source-to-caps ∙ sym new-read
      ∙ cong cap-cell C.circle-composition
  common-square-comparison = projected-expansion
    ∙ cong (λ p → source-path ∙ p ∙ final-path) undo-read
    ∙ cong (source-path ∙_) (sym (assoc (read-cell Src.CommonSource.panel) (sym new-read) final-path))
    ∙ assoc source-path (read-cell Src.CommonSource.panel) (sym new-read ∙ final-path)
    ∙ cong (_∙ (sym new-read ∙ final-path)) exact-image
    ∙ sym (assoc (read-cell Src.P.panel) (cong send Src.source-to-caps)
      (sym new-read ∙ final-path))
