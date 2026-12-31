{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbe where

-- The two projective variables and two universal mod-two classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbeBase public using (P; a; b; u; B; module I; module L; value)
open import SuspendedProjectiveClass using (K)
open import TwentyRelativeDomain using (add)

G : Pointed₀
G = Product∙ P (Product∙ (K 51) (K 48))

p : G →∙ P
p = fst , refl
v : G →∙ K 51
v = (λ z → fst (snd z)) , refl
r : G →∙ K 48
r = (λ z → snd (snd z)) , refl

ip : P →∙ G
ip = left-inclusion _ _
iv : K 51 →∙ G
iv = right-inclusion P _ ∘∙ left-inclusion _ _
ir : K 48 →∙ G
ir = right-inclusion P _ ∘∙ right-inclusion _ _

x : G →∙ K 51
x = add 51 (a ∘∙ p) (Sq⁺∙ 48 3 ∘∙ r)
w : G →∙ K 61
w = Sq⁺∙ 54 7 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ v))
