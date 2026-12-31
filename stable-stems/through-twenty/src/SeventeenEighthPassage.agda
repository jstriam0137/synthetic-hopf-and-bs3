{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEighthPassage where

-- The sixteen-dimensional quotient in the previous stem forces
-- the entire eight-element boundary to be visible. Hence H₉ is
-- zero here, and suspension onto π₂₆(S⁹) is surjective.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
open import EightLetterWhitehead using (module L)
import EightLetterFibre
import EightLetterExact as Last
import EightBinaryHalves
import CrowdedBoundary
open IsGroupHom

A₇ = π'Gr 23 (S₊∙ 7)
A₈ = π'Gr 24 X
A₉ = π'Gr 25 (S₊∙ 9)
Y = π'Gr 26 (S₊∙ 17)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 23
E₈ = suspMapπ'Hom {A = X} 24
E² = compGroupHom E₇ E₈

module On (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j)
  private module H = L.With h j (λ _ → refl) 24
  module A = L.Source 24
  module B = L.Target 24
  private module V = L.Target 25
  module Half = EightBinaryHalves.On h p
  i = G.A→B 24
  d = compGroupHom V.down (F.B→fib 24)

  abstract
    previous : (x : fst A₈) → isInKer E₈ x → isInIm d (fst i x)
    previous x t = T.map (λ { (v , q) → fst V.up v ,
      cong (fst (F.B→fib 24)) (Iso.ret (fst V.adj) v) ∙ q })
      (F.Ker-fib→A⊂Im-B→fib 24 (fst i x) (H.lower x
        ∙ cong (fst A.down) t ∙ pres1 (snd A.down)))

    six : Killed 6 Y → (x : fst A₈) → isInKer E₈ x → isInKer i (pos 6 ℤ[ A₈ ]· x)
    six top x t = homPresℤ· i x (pos 6) ∙ T.rec (S.squash₂ _ _) (λ { (v , r) →
      cong (pos 6 ℤ[ π'Gr 24 F.fib ]·_) (sym r) ∙ send {n = 6} d v (top v) }) (previous x t)

  module Given (first : Killed 2 (π'Gr 22 (S₊∙ 22))) (second : Killed 2 (π'Gr 23 (S₊∙ 22)))
    (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁)
    (a : Fin 128 ≃ fst Last.A₈) (b : Fin 16 ≃ fst Last.A₉)
    (small : Bound 8 (fst (π'Gr 25 (S₊∙ 17)))) where
    private
      module P = Last.Given.On.At first second h p chart using (inject; surject)
      module U = Last.Given.On first second h p using (module K)
      bridge = BijectionIsoToGroupEquiv (bijIso (G.A→B 23) P.inject P.surject)
      module D = L.Degree h j (λ _ → refl) 23 (snd (fst bridge)) using (boundary; following; previous)
      module K = CrowdedBoundary.At Last.E₈ a b

      abstract
        injective : isInjective D.boundary
        injective = K.injective D.boundary D.previous 7 (15 , refl) small

        onto-i : isSurjective i
        onto-i y = G.Ker-B→fib⊂Im-A→B 23 y (isContr→isProp (U.K.gap chart) _ _)

    abstract
      onto : isSurjective E₈
      onto y = T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (x , r) → x , H.square x ∙ cong (fst A.up) (cong (fst H.project) r ∙ q)
          ∙ Iso.sec H.adj y }) (onto-i v) })
        (F.Ker-A→B⊂Im-fib→A 24 (fst A.down y)
          (sym (Iso.ret (fst B.adj) _) ∙ cong (fst B.down) (injective _ (D.following y))
            ∙ pres1 (snd B.down)))
