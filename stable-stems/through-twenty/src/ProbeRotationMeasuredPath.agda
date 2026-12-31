{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationMeasuredPath where

-- Replace a fourth-stage restriction by its primary formula on M.
-- The resulting reading needs no choice of the intervening homotopy.
-- The first and last tracks are parameters, not inferred from mere
-- equality of cohomology classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import TwentyRelativeDomain using (K)
open import ProbeRotationColumns using (M; entry; value)
open import ProbeWideMark using (W; character; to-U; kills)
import ProbeRotationNormalization
import ProbeWideSelect
import EMTrackTest

open import R43FreeLoop public using (operation)
import R43FreeLoop

private module E = EMTrackTest.At 58 using (module D; module On)
private module S = E.On W character
open E.D.On W using (Track)
Null : (typ W → typ (K 60)) → Type
Null f = Track f (λ _ → pt (K 60))

turn : {a : typ W → typ (K 60)} → Null a → Null a
turn p x = p x ∙ cup-loop 59 (fst ProbeWideSelect.source (fst to-U x))

abstract
  live : {a : typ W → typ (K 60)} (p : Null a) → S.read p (turn p) ≡ true
  live p = S.along p (ProbeWideSelect.source ∘∙ to-U) ∙ ProbeWideSelect.live

  represents : ∣ operation ∣₂ ≡ value
  represents = refl

module On (u : W →∙ M)
  (p : SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53)
  (q : SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55)
  (r : coHomFun∙ 60 u value ≡ 0ₕ∙ 60) where
  private module A = ProbeRotationNormalization.On u using (adjusted; third; vanishes)
  open A public using (adjusted)
  End = Null (fst (operation ∘∙ adjusted))

  abstract
    possible : T.∥ End ∥₁
    possible = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso
      (cong (coHomFun∙ 60 adjusted) represents ∙ A.third ∙ r))

  module From (z : M →∙ K 60) (column : ∣ z ∣₂ ≡ value) where
    private
      abstract
        path : T.∥ E.D.On.Track M (fst z) (fst operation) ∥₁
        path = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso (column ∙ sym represents))

    module Along {a : typ W → typ (K 60)}
        (start : Track a (fst (z ∘∙ adjusted))) (end : End) where
      private
        module B = S.Through adjusted (A.vanishes p q) {fst z} {fst operation} path start end
          using (bit; changes; computes; immaterial; route)
      open B public using (bit; computes; changes; route; immaterial)
      abstract
        flip : (h : Null a) → bit h ≡ EMTrackTest.F._+_ true (bit (turn h))
        flip h = changes h (turn h) ∙ cong (EMTrackTest.F._+ bit (turn h)) (live h)

    -- The class of each middle entry suffices. In particular no
    -- homotopy from the chosen representative has to be provided.
    module ByClasses {a : typ W → typ (K 60)}
        (start : Track a (fst (z ∘∙ adjusted)))
        (x : W →∙ K 53) (y : W →∙ K 54)
        (cx : ∣ entry 3 ∘∙ adjusted ∣₂ ≡ ∣ x ∣₂)
        (cy : ∣ entry 4 ∘∙ adjusted ∣₂ ≡ ∣ y ∣₂) where
      v : typ W → typ M
      v w = fst (fst adjusted w) , fst x w , fst y w
      Final = Null (λ w → fst operation (v w))
      private
        module L = R43FreeLoop.On.Along W character kills {fst adjusted} {v} using (Link; invariant)
        abstract
          links : T.∥ L.Link ∥₁
          links = T.rec T.squash₁ (λ i → T.map
            (λ j w r → fst (fst adjusted w) , fst (i r) w , fst (j r) w)
            (Iso.fun ST.PathIdTrunc₀Iso cy)) (Iso.fun ST.PathIdTrunc₀Iso cx)
      module Given (end : Final) where
        private
          module F = EMTrackTest.F
          route : L.Link → End
          route l w = cong (fst operation) (l w) ∙ end w
          module B (l : L.Link) = Along start (route l)
          abstract
            agree : (h : Null a) (l l′ : L.Link) → B.bit l h ≡ B.bit l′ h
            agree h l l′ = T.rec (F.is-set _ _) (λ e →
              B.computes l h e ∙ S.compose h (B.route l′ e) (B.route l e)
              ∙ cong (S.read h (B.route l′ e) F.+_)
                (cong (fst character) (E.D.On.before W start
                    (λ w → e (fst adjusted w) ∙ route l′ w) (λ w → e (fst adjusted w) ∙ route l w)
                  ∙ E.D.On.before W (λ w → e (fst adjusted w)) (route l′) (route l)
                  ∙ E.D.On.after W (λ w → cong (fst operation) (l′ w))
                      (λ w → cong (fst operation) (l w)) end)
                ∙ L.invariant l′ l)
              ∙ F.+IdR _ ∙ sym (B.computes l′ h e)) path

        bit : Null a → Bool
        bit h = T.rec→Set F.is-set (λ l → B.bit l h) (agree h) links

        abstract
          computes : (h : Null a) (l : L.Link) → bit h ≡ B.bit l h
          computes h l = cong (T.rec→Set F.is-set (λ k → B.bit k h) (agree h))
            (T.squash₁ links T.∣ l ∣₁)

          changes : (h k : Null a) → bit h ≡ S.read h k F.+ bit k
          changes h k = T.rec (F.is-set _ _) (λ l → computes h l ∙ B.changes l h k
            ∙ cong (S.read h k F.+_) (sym (computes k l))) links

          flip : (h : Null a) → bit h ≡ true F.+ bit (turn h)
          flip h = changes h (turn h) ∙ cong (F._+ bit (turn h)) (live h)
