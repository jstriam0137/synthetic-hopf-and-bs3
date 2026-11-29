{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CanonicalPanel where

-- Full sections with two fixed endpoint caps glue over a suspension.
-- The disk of such squares is contractible because its ambient suspended
-- interval is contractible; no truncation is imposed on the target sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; interval-contr; mirror)

private variable ℓ ℓP : Level

chamber : {A : Type ℓ} → A → Interval → S.Susp A
chamber k = S.suspFun (λ (_ : Unit) → k)
mirror-natural : {A : Type ℓ} (k : A) (i : Interval)
  → chamber k (mirror i) ≡ S.invSusp (chamber k i)
mirror-natural k S.north = refl
mirror-natural k S.south = refl
mirror-natural k (S.merid tt i) = refl

module Glue {A : Type ℓ} (P : S.Susp A → Type ℓP) (n : P S.north) (s : P S.south) where
  Relative = R.Sections.Data P S.north S.south n s
  OnArc : A → Type ℓP
  OnArc k = R.Sections.Data (λ i → P (chamber k i)) S.north S.south n s

  restrict : Relative → (k : A) → OnArc k
  restrict v k = (λ i → v .fst (chamber k i)) , v .snd

  close : ((k : A) → OnArc k) → Relative
  close w .fst S.north = n
  close w .fst S.south = s
  close w .fst (S.merid k i) = hcomp
    (λ j → λ { (i = i0) → w k .snd .fst j ; (i = i1) → w k .snd .snd j })
    (w k .fst (S.merid tt i))
  close w .snd = refl , refl

  close-restrict : (v : Relative) → close (restrict v) ≡ v
  close-restrict v h .fst S.north = v .snd .fst (~ h)
  close-restrict v h .fst S.south = v .snd .snd (~ h)
  close-restrict v h .fst (S.merid k i) = hfill
    (λ j → λ { (i = i0) → v .snd .fst j ; (i = i1) → v .snd .snd j })
    (inS (v .fst (S.merid k i))) (~ h)
  close-restrict v h .snd .fst j = v .snd .fst (~ h ∨ j)
  close-restrict v h .snd .snd j = v .snd .snd (~ h ∨ j)

  restrict-close : (w : (k : A) → OnArc k) (k : A) → restrict (close w) k ≡ w k
  restrict-close w k h .fst S.north = w k .snd .fst (~ h)
  restrict-close w k h .fst S.south = w k .snd .snd (~ h)
  restrict-close w k h .fst (S.merid tt i) = hfill
    (λ j → λ { (i = i0) → w k .snd .fst j ; (i = i1) → w k .snd .snd j })
    (inS (w k .fst (S.merid tt i))) (~ h)
  restrict-close w k h .snd .fst j = w k .snd .fst (~ h ∨ j)
  restrict-close w k h .snd .snd j = w k .snd .snd (~ h ∨ j)

  paste : (u v : Relative) → ((k : A) → restrict u k ≡ restrict v k) → u ≡ v
  paste u v h = sym (close-restrict u) ∙ cong close (funExt h) ∙ close-restrict v

SquareAt : {A : Type ℓ} → S.Susp A → Type ℓ
SquareAt s = R.Labels.SquareAt S.merid S.north S.south s (S.invSusp s)
north : {A : Type ℓ} → SquareAt {A = A} S.north
north = R.vertical (S.merid S.north) (S.merid S.south)
south : {A : Type ℓ} → SquareAt {A = A} S.south
south = R.horizontal (S.merid S.north) (S.merid S.south)

Disk : Type₀
Disk = R.Sections.Data (SquareAt {A = Unit}) S.north S.south north south

private
  suspended-interval-contr : isContr (S.Susp Interval)
  suspended-interval-contr = isOfHLevelRespectEquiv 0
    (S.congSuspEquiv (isContr→Equiv (tt , λ { tt → refl }) interval-contr)) interval-contr

  square-contr : (i : Interval) → isContr (SquareAt i)
  square-contr i = isOfHLevelPathP 0
    (isContr→isContrPath suspended-interval-contr _ _) _ _

disk-contr : isContr Disk
disk-contr = isContrΣ (isContrΠ square-contr) λ f → isContrΣ
  (isContr→isContrPath (square-contr S.north) (f S.north) north)
  (λ _ → isContr→isContrPath (square-contr S.south) (f S.south) south)

disk-space-contr : isContr (S.Susp Interval)
disk-space-contr = suspended-interval-contr

module Send {A : Type ℓ} (k : A) where
  f = S.suspFun (chamber k)
  send : (i : Interval) → SquareAt i → SquareAt (chamber k i)
  send i d = R.Labels.change S.merid refl refl refl (mirror-natural k i)
    (R.map-square f d)

  send-north : send S.north north ≡ north
  send-north = R.Labels.mark-vertical S.merid
    (R.Mapping.vertical-cap f (S.merid S.north) (S.merid S.south)) refl refl refl refl
  send-south : send S.south south ≡ south
  send-south = R.Labels.mark-horizontal S.merid
    (R.Mapping.horizontal-cap f (S.merid S.north) (S.merid S.south)) refl refl refl refl refl refl

  normalize : Reader.Panels (S.north , S.south , λ i → S.merid (chamber k i))
    → Glue.OnArc (SquareAt {A = A}) north south k
  normalize u .fst i = R.Labels.change S.merid refl refl refl (mirror-natural k i) (u .fst i)
  normalize u .snd .fst = R.Labels.mark-vertical S.merid (u .snd .fst) refl refl refl refl
  normalize u .snd .snd = R.Labels.mark-horizontal S.merid (u .snd .snd) refl refl refl refl refl refl

  send-panel : Disk → Glue.OnArc (SquareAt {A = A}) north south k
  send-panel d = normalize (Reader.map-panel f d)

  send-panel-readback : (d : Disk) (i : Interval) → send-panel d .fst i ≡ send i (d .fst i)
  send-panel-readback d i = refl

module Canonical (A : Type ℓ) where
  module G = Glue (SquareAt {A = A}) north south
  canonical : G.Relative
  canonical = G.close (λ k → Send.send-panel k (disk-contr .fst))

  canonical-panel : (k : A) → G.restrict canonical k ≡ Send.send-panel k (disk-contr .fst)
  canonical-panel = G.restrict-close (λ k → Send.send-panel k (disk-contr .fst))

  DiskRestrictions : G.Relative → Type ℓ
  DiskRestrictions v = (k : A) → Σ Disk (λ d → G.restrict v k ≡ Send.send-panel k d)

  compare : (u v : G.Relative) → DiskRestrictions u → DiskRestrictions v → u ≡ v
  compare u v l r = G.paste u v λ k → l k .snd
    ∙ cong (Send.send-panel k) (isContr→isProp disk-contr (l k .fst) (r k .fst))
    ∙ sym (r k .snd)
