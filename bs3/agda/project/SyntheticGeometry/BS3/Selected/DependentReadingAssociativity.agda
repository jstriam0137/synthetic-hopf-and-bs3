{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingAssociativity where

-- Associativity of the complete dependent reader. Its frame correction
-- is the literal path associator, with the exact composite-transport cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.SubstCompositeAssociativity as Transport

module Family {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB) where
  module D = Data.Family B

  associate : {s t u v : D.Total}
    (d : D.Data s t) (e : D.Data t u) (f : D.Data u v)
    → D.compose d (D.compose e f) ≡ D.compose (D.compose d e) f
  associate {s = s} {t = t} {u = u} {v = v} (p , r) (q , h) (z , k) =
    D.assemble {s = s} {t = v} (assoc p q z) cell
    where
    a = snd s
    b = snd t
    H = subst B z
    old = substComposite B p (q ∙ z) a
    next = cong (subst B (q ∙ z)) r
    cross = substComposite B q z b
    cross₀ = substComposite B q z (subst B p a)
    middle = cong (H ∘ subst B q) r
    last = cong H h
    new = substComposite B (p ∙ q) z a
    first = substComposite B p q a
    mapped = cong H first
    correction = cong (λ w → subst B w a) (assoc p q z)

    naturality : next ∙ cross ≡ cross₀ ∙ middle
    naturality = Square→compPath (λ i j → substComposite B q z (r i) j)

    collect : mapped ∙ middle ∙ last ∙ k
      ≡ cong H (first ∙ cong (subst B q) r ∙ h) ∙ k
    collect = cong (mapped ∙_)
        (assoc middle last k
        ∙ cong (_∙ k) (sym (congFunct H (cong (subst B q) r) h)))
      ∙ assoc mapped (cong H (cong (subst B q) r ∙ h)) k
      ∙ cong (_∙ k) (sym (congFunct H first (cong (subst B q) r ∙ h)))

    cell : old ∙ next ∙ cross ∙ last ∙ k
      ≡ correction ∙ new ∙ cong H (first ∙ cong (subst B q) r ∙ h) ∙ k
    cell = cong (old ∙_)
        (assoc next cross (last ∙ k)
        ∙ cong (_∙ last ∙ k) naturality
        ∙ sym (assoc cross₀ middle (last ∙ k)))
      ∙ assoc old cross₀ (middle ∙ last ∙ k)
      ∙ cong (_∙ middle ∙ last ∙ k) (sym (Transport.associate B p q z a))
      ∙ sym (assoc correction (new ∙ mapped) (middle ∙ last ∙ k))
      ∙ cong (correction ∙_)
        (sym (assoc new mapped (middle ∙ last ∙ k))
        ∙ cong (new ∙_) collect)
