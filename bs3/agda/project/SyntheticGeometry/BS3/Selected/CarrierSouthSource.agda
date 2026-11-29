{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthSource where

-- A concrete south-pole source normalization.  The arbitrary complete
-- source-panel comparison is identified with this explicit map/read/rebase
-- path before mapping into the target sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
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
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierSouthSourceData as Fixed
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.CarrierColumns as Columns
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Rebase
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapExtraction as Extraction
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

module Source (input : Signed.Info not) where
  module C = Common.CircleSource input
  open Fixed.Source input public hiding (module C)

  exact-source : cong (λ p → p .fst S.south) C.complete-source ≡ comparison
  exact-source = isContr→isProp
    (isContr→isContrPath (P.squares-contractible S.south) _ _) _ _

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Src = Source input
  module M = Image.Reading input A B e k
  module I = Induced.Reading input A B e k
  module C = Common.Reading input A B e k

  send : Src.SourceSquare → R.Oriented (I.observation .snd .snd S.north)
    (I.observation .snd .snd S.south) (I.observation .snd .snd S.south)
    (I.observation .snd .snd S.north)
  send = E.mapped M.f (I.reads S.north) (I.reads S.south) (I.reads S.south) (I.reads S.north)

  read-cell : (u : Reader.Panels Src.C.observation)
    → Src.P.Read.action I.reading u .fst S.south ≡ send (u .fst S.south)
  read-cell u = sym (substCommSlice Reader.Panels
    (λ z → R.Oriented (z .snd .snd S.north) (z .snd .snd S.south)
      (z .snd .snd S.south) (z .snd .snd S.north))
    (λ z d → d .fst S.south) (I.reading .snd) (Reader.map-panel M.f u))

  source-action : Src.P.Read.action I.reading Src.P.panel ≡ Src.P.Read.action I.reading Src.C.panel
  source-action = cong (Src.P.Read.action I.reading) Src.C.complete-source

  exact-image : cong (λ p → p .fst S.south) source-action ∙ read-cell Src.C.panel
    ≡ read-cell Src.P.panel ∙ cong send Src.comparison
  exact-image = Square→compPath (λ t u → read-cell (Src.C.complete-source t) u)
    ∙ cong (read-cell Src.P.panel ∙_) (cong (cong send) Src.exact-source)

  cap-action-naturality :
    cong (T.extract {z = I.observation}) source-action
      ∙ T.extract-action M.f (I.reading .snd) Src.C.panel
    ≡ T.extract-action M.f (I.reading .snd) Src.P.panel
      ∙ cong (T.action M.f C.marking) Src.C.complete-caps
  cap-action-naturality = Square→compPath
    (λ t u → T.extract-action M.f (I.reading .snd) (Src.C.complete-source t) u)

  complete-image-expansion : C.complete-image
    ≡ cong (T.extract {z = I.observation}) source-action
      ∙ T.extract-action M.f (I.reading .snd) Src.C.panel
      ∙ C.circle-composition
  complete-image-expansion = assoc
      (T.extract-action M.f (I.reading .snd) Src.P.panel)
      (cong (T.action M.f C.marking) Src.C.complete-caps) C.circle-composition
    ∙ cong (_∙ C.circle-composition) (sym cap-action-naturality)
    ∙ sym (assoc (cong (T.extract {z = I.observation}) source-action)
      (T.extract-action M.f (I.reading .snd) Src.C.panel) C.circle-composition)

  cap-cell : T.Caps C.Target.boundary → Squares.South C.Target.boundary
  cap-cell c = c .snd .fst

  new-read : C.image-caps .snd .fst ≡ send (Src.C.panel .fst S.south)
  new-read = Squares.south-action M.f
    {r = λ { true → Src.P.leg S.north ; false → Src.P.leg S.south }}
    {t = λ { true → I.observation .snd .snd S.north ; false → I.observation .snd .snd S.south }}
    (λ { true → I.reads S.north ; false → I.reads S.south })
    (T.extract {z = Src.C.observation} Src.C.panel)

  extract-new : T.extract {z = I.observation} (Src.P.Read.action I.reading Src.C.panel)
    ≡ C.image-caps
  extract-new = T.extract-action M.f (I.reading .snd) Src.C.panel

  extraction-readback : cong cap-cell extract-new ∙ new-read ≡ read-cell Src.C.panel
  extraction-readback = Extraction.south
    {z = Reader.post M.f Src.C.observation} {z′ = I.observation}
    (I.reading .snd) (Reader.map-panel M.f {z = Src.C.observation} Src.C.panel)

  private
    source-path = cong (λ p → p .fst S.south) source-action
    final-path = cong cap-cell C.circle-composition

    undo-read : cong cap-cell extract-new ≡ read-cell Src.C.panel ∙ sym new-read
    undo-read = sym (compPathr-cancel (sym new-read) (cong cap-cell extract-new))
      ∙ cong (_∙ sym new-read) extraction-readback

    projected-expansion : cong cap-cell C.complete-image
      ≡ source-path ∙ cong cap-cell extract-new ∙ final-path
    projected-expansion = cong (cong cap-cell) complete-image-expansion
      ∙ congFunct cap-cell (cong (T.extract {z = I.observation}) source-action)
        (extract-new ∙ C.circle-composition)
      ∙ cong (source-path ∙_) (congFunct cap-cell extract-new C.circle-composition)

  common-square-comparison : cong cap-cell C.complete-image
    ≡ read-cell Src.P.panel ∙ cong send Src.comparison ∙ sym new-read
      ∙ cong cap-cell C.circle-composition
  common-square-comparison = projected-expansion
    ∙ cong (λ p → source-path ∙ p ∙ final-path) undo-read
    ∙ cong (source-path ∙_) (sym (assoc (read-cell Src.C.panel) (sym new-read) final-path))
    ∙ assoc source-path (read-cell Src.C.panel) (sym new-read ∙ final-path)
    ∙ cong (_∙ (sym new-read ∙ final-path)) exact-image
    ∙ sym (assoc (read-cell Src.P.panel) (cong send Src.comparison)
      (sym new-read ∙ final-path))
