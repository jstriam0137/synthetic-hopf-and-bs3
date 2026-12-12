{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesCone where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (coHomFun)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import StemSeven.JamesReading as J₂
import StemSeven.JamesFinite as J₃
import StemSeven.JamesDimension as Dimension
import StemSeven.JamesCover as Third
open import StemSeven.JamesMixedBoundary using (Cone; collapse; frame; α)

private
  chart = J₂.J₂.C≃J₂
  raw : Dimension.Stage.𝕁 2 → Dimension.Stage.𝕁 3
  raw = I.incl {X∙ = Dimension.X} {n = 2}
Top = P.cofib raw
embed : typ J₃.three → Top
embed = P.inr
sew : (x : Dimension.Stage.𝕁 2) → Path Top (P.inl tt) (embed (raw x))
sew = P.push

-- Each meridian is the characteristic path closed by its bond to the
-- second-stage copy inside the cofiber. Both poles are fixed explicitly.
top-sphere : S₊ 12 → Top
top-sphere north = P.inl tt
top-sphere south = P.inr (pt J₃.three)
top-sphere (merid s i) = (sew (fst chart (α s)) ∙ cong embed (snd (fst Third.pointed-cover s))) i

frame-collapse : (embed ∘ frame) ≡ top-sphere ∘ collapse
frame-collapse j (P.inl tt) = P.inr (pt J₃.three)
frame-collapse j (P.inr x) = P.push (fst chart x) (~ j)
frame-collapse j (P.push s i) =
  compPath-filler' (sew (fst chart (α s))) (cong embed (snd (fst Third.pointed-cover s))) j (~ i)

private
  distinguish : (f g : S₊ 12 → coHomK 12) →
    f ∘ collapse ≡ g ∘ collapse → PT.∥ f ≡ g ∥₁
  distinguish f g p = PT.map (λ t → funExt (out (λ x → cong r (sym (retEq chart x)) ∙ t (fst chart x))))
    (Dimension.dim-stage₂ (λ y → r (invEq chart y) ≡ at)
      (λ y → isConnectedSubtr 9 2 (isConnectedPath 11 (isConnectedPath 12 (isConnectedKn 11) _ _) _ _)))
    where
    r : (x : typ J₂.stage) → f north ≡ g north
    r x = λ i → p i (P.inr x)
    at = r (pt J₂.stage)
    tip = λ i → p i (P.inl tt)
    out : ((x : typ J₂.stage) → r x ≡ at) → (s : S₊ 12) → f s ≡ g s
    out h north = at
    out h south = tip
    out h (merid z i) = subst (λ q → PathP (λ j → f (merid z j) ≡ g (merid z j)) q tip)
      (h (α z)) (λ k l → p l (P.push z (~ k))) i

-- Precomposing with the top-cell collapse is injective at H¹².
collapse-mono : (x y : coHom 12 (S₊ 12)) →
  coHomFun 12 collapse x ≡ coHomFun 12 collapse y → x ≡ y
collapse-mono = ST.elim2 (λ x y → isProp→isSet (λ f g → funExt λ p → ST.squash₂ x y (f p) (g p)))
  (λ f g p → Iso.inv ST.PathIdTrunc₀Iso
    (PT.rec PT.squash₁ (distinguish f g) (Iso.fun ST.PathIdTrunc₀Iso p)))
