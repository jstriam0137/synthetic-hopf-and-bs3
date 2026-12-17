{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthInjection where

-- E₅ in stem seven is injective, so ν₁₁ lifts through the James
-- homomorphism in stem eight. Precomposing the lift by ν₁₄ hits ν₁₁²,
-- the entire source of the possible suspension kernel in stem ten.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SevenFibreHopf using (module Adj)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import LowProducts using (ν; ν·ν)
open import UnstableClient using (double-injective)
import StemSeven.Cyclic120 as Cyclic
import SixRestriction as R
import FifthRange
import HopfLiftDesuspension
import SixColumns
import SixClassification
import SixJames
import SixFibre
open IsGroupHom

private
  X = S₊∙ 5
  Y = S₊∙ 10
  Z = Ω (S₊∙ 11)
  lower = suspMapπ'Hom {A = X} 11
  σ = toSuspPointed Y
  top = π'Gr 15 Z
  adj = Adj.adj Y 15
  chart = compGroupEquiv (sixth-stem 3) (GroupIso→GroupEquiv (invGroupIso adj))
  module Target = Cyclic.Chart 1 top chart
  abstract
    injective-lower : isInjective lower
    injective-lower x p = double-injective x (cong (fst e) p ∙ pres1 (snd e))
      where
      e : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 12 (S₊∙ 6)) (π'Gr 13 (S₊∙ 7))
      e = suspMapπ'Hom {A = S₊∙ 6} 12

    generator : Target.generator ≡ S.∣ σ ∘∙ (ν 5 ∘∙ ν 8) ∣₂
    generator = cong (Iso.inv (fst adj))
      (sixth-stem-at-one 3 ∙ sym (ν·ν 3)
        ∙ cong S.∣_∣₂ (sym (HopfLiftDesuspension.suspend-composite-at 12 15 (ν 5) (ν 8))
          ∙ bot□ {A = Y} 15 (ν 5 ∘∙ ν 8))) ∙ Iso.ret (fst adj) _

  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    module C = SixClassification.On h p
    module D = SixFibre.On h (fst p)
    module F = D.F
    module G = D.G
    module P = SixColumns.On h C.pulls

    abstract
      acyclic : All G.fib 15
      acyclic A = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) A 15
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          A 16 (FifthRange.On.embedding (fst h) A (P.ten A) (P.fifteen A)))) (pt F.fib)

      bottom : isContr (π' 11 G.fib)
      bottom = detect 10 G.fib (isConnectedSubtr 3 6 D.second)
        (λ A → down A 11 (down A 12 (down A 13 (D.acyclic C.comparison A))))

      upper : isContr (π' 15 G.fib)
      upper = detect 14 G.fib (isConnectedSubtr 3 6 D.second) acyclic

      project-mono : isInjective (F.fib→A 11)
      project-mono v q = T.rec (S.squash₂ _ _) (λ { (u , r) → sym r
        ∙ cong (fst (G.A→B 11)) (injective-lower u
          (lower-square u ∙ cong (fst (Adj.up X 11)) (cong (fst (F.fib→A 11)) r ∙ q)
            ∙ pres1 (snd (Adj.up X 11)))) ∙ pres1 (snd (G.A→B 11)) })
        (G.Ker-B→fib⊂Im-A→B 10 v (isContr→isProp bottom _ _))
        where
        lower-square : (x : π' 12 X) → fst lower x ≡
          fst (Adj.up X 11) (fst (F.fib→A 11) (fst (G.A→B 11) x))
        lower-square = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = X} 11 u)
          ∙ cong (fst (Adj.up X 11)) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      previous : isSurjective (F.A→B 12)
      previous y = F.Ker-B→fib⊂Im-A→B 11 y (project-mono _
        (F.Im-B→fib⊂Ker-fib→A 11 _ T.∣ y , refl ∣₁))

      through : (x : π' 13 (Ω (S₊∙ 6))) →
        fst (F.A→B 15) (S.map (_∘∙ ν 8) x) ≡ S.map (_∘∙ ν 8) (fst (F.A→B 12) x)
      through = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂ (sym (∘∙-assoc h f (ν 8)))

      hit : isInIm (F.A→B 15) Target.generator
      hit = T.map (λ { (x , q) → S.map (_∘∙ ν 8) x , through x
        ∙ cong (S.map (_∘∙ ν 8)) q ∙ cong S.∣_∣₂ (∘∙-assoc σ (ν 5) (ν 8)) ∙ sym generator })
        (previous S.∣ σ ∘∙ ν 5 ∣₂)

      onto : isSurjective (F.A→B 15)
      onto y = let k = pos (fst (invEq (fst chart) y)) in T.map (λ { (x , q) →
        k ℤ[ π'Gr 15 (Ω (S₊∙ 6)) ]· x , homPresℤ· (F.A→B 15) x k
          ∙ cong (k ℤ[ top ]·_) q ∙ Target.generates y }) hit

      mono : isInjective (F.fib→A 14)
      mono y q = T.rec (S.squash₂ _ _) (λ { (z , r) → sym r ∙
        F.Im-A→B⊂Ker-B→fib 14 z (onto z) }) (F.Ker-fib→A⊂Im-B→fib 14 y q)

E₅ = suspMapπ'Hom {A = S₊∙ 5} 14

private
  module Last (h : SixJames.James) (p : SixJames.Agreement h) where
    open On h p
    a = fst (Adj.adj X 14)
    project = F.fib→A 14
    include = G.A→B 14
    abstract
      square : (x : π' 15 X) → fst E₅ x ≡ Iso.fun a (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = X} 14 f)
        ∙ cong (Iso.fun a) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      reflect : isInjective E₅
      reflect x q = T.rec (S.squash₂ _ _) (λ { (v , r) → sym r
        ∙ cong (fst (G.fib→A 14)) (isContr→isProp upper v _) ∙ pres1 (snd (G.fib→A 14)) })
        (G.Ker-A→B⊂Im-fib→A 14 x (mono (fst include x)
          (sym (Iso.ret a _) ∙ cong (Iso.inv a) (sym (square x) ∙ q) ∙ pres1 (snd (Adj.down X 14)))))

abstract
  injective : isInjective E₅
  injective x q = T.rec (S.squash₂ _ _) (λ { (h , p) → Last.reflect h p x q }) SixJames.extension
